#include "ModMenu/BotTab.h"
#include "ModMenu/MemoryHelper.h"
#include "ModMenu/ModMenu.h"

#include <atomic>
#include <chrono>
#include <cmath>
#include <condition_variable>
#include <cstdio>
#include <cstring>
#include <dlfcn.h>
#include <fstream>
#include <iostream>
#include <list>
#include <map>
#include <mutex>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <unistd.h>
#include <vector>
#include <algorithm>

namespace AllOffsets {
    constexpr uintptr_t GetRandomFillItem           = 0x262E7E8;
    constexpr uintptr_t ExplodeCurrentItem          = 0x378DD34;
    constexpr uintptr_t ExplodeAll                  = 0x378E1B0;
    constexpr uintptr_t IncreaseExplosion           = 0x29E4D6C;
    constexpr uintptr_t TntTryExplode               = 0x29E3B90;
    constexpr int       TntConfigOffset             = 0xC8;
    constexpr int       TntExplodeRadiusOff         = 0x0;
    constexpr uintptr_t IsSwappable                 = 0x29E4DC0;
    constexpr uintptr_t GetMyScore                  = 0x1A814F4;
    constexpr uintptr_t get_DragonBallCount         = 0x17555A4;
    constexpr uintptr_t GetCardCount                = 0x152E5E4;
    constexpr uintptr_t GetRewardType               = 0x2089D60;
    constexpr uintptr_t IsStepClaimed               = 0x1526D38;
    constexpr uintptr_t IsStyledNameUnlocked        = 0x1493168;
    constexpr uintptr_t IsFrameUnlocked             = 0x149314C;
    constexpr uintptr_t IsBadgeUnlocked             = 0x14933DC;
    constexpr uintptr_t AddFrame                    = 0x148BEC0;
    constexpr uintptr_t AddBadge                    = 0x148C040;
    constexpr uintptr_t AddNameStyle                = 0x148BF80;
    constexpr uintptr_t GoalManager_GetCurrentGoals = 0x2D4F7E0;
    constexpr uintptr_t GoalTuple_GoalType_Offset   = 0x10;
    constexpr uintptr_t GoalTuple_LeftCount_Offset  = 0x18;
    constexpr uintptr_t Il2CppArray_LengthOffset    = 0x18;
    constexpr uintptr_t Il2CppArray_DataOffset      = 0x20;
    constexpr uintptr_t GetColors                   = 0x262D944;
    constexpr uintptr_t Field_ColorsArray_Offset    = 0x28;
    constexpr uintptr_t List_ItemsOffset            = 0x10;
    constexpr uintptr_t List_SizeOffset             = 0x18;
}

namespace GoalTypes {
    constexpr int Bear        = 55;
    constexpr int Coil        = 64;
    constexpr int CoilCollect = 65;
}

namespace {

std::atomic<bool> enableChaosMode{false};
std::atomic<bool> explosiveWin_Single{false};
std::atomic<bool> megaExplosion{false};
std::atomic<bool> tntRadiusEnabled{false};
const int TNT_RADIUS_VALUE = 10;

std::atomic<int>  unlockMode{0};
std::atomic<bool> enableUnlockToggle{false};

std::atomic<int>  autoCompleteMode{0};
std::atomic<bool> enableAutoCompleteToggle{false};

std::atomic<bool> maxDragonBalls{false};
std::atomic<bool> customTrainScore{false};
std::atomic<int>  trainScoreValue{1000};

std::atomic<bool> g_ExplosiveAutoPaused{false};
std::atomic<int>  g_ExplosivePauseReason{0};
std::atomic<void*> g_lastGoalManager{nullptr};

uintptr_t g_il2cppBase = 0;

unsigned int (*old_GetRandomFillItem)(void*, void*) = nullptr;
void (*old_ExplodeCurrentItem)(void*, void*) = nullptr;
void (*old_IncreaseExplosion)(void*) = nullptr;
void (*old_TryExplode)(void*, void*) = nullptr;
bool (*old_IsSwappable)(void*) = nullptr;
int  (*old_GetMyScore)(void*, int) = nullptr;
int  (*old_get_DragonBallCount)(void*) = nullptr;
int  (*old_GetCardCount)(void*, int, int) = nullptr;
bool (*old_IsStyledNameUnlocked)(void*, int) = nullptr;
bool (*old_IsFrameUnlocked)(void*, int) = nullptr;
bool (*old_IsBadgeUnlocked)(void*, int) = nullptr;
void (*old_AddFrame)(void*, int, std::string) = nullptr;
void (*old_AddBadge)(void*, int, std::string) = nullptr;
void (*old_AddNameStyle)(void*, int, std::string) = nullptr;
void* (*old_GoalMgr_GetCurrentGoals)(void*) = nullptr;
void* (*g_GetColors)(void*) = nullptr;

inline bool IsValidPtr(void* p) {
    uintptr_t v = reinterpret_cast<uintptr_t>(p);
    return v > 0x10000000ULL && v < 0x0000FFFFFFFFFFFFULL && ((v & (sizeof(void*) - 1)) == 0);
}

struct LiveGoalState {
    bool hasLiveData = false;
    std::map<int, int> remainingByType;
};

inline LiveGoalState ReadLiveGoalsFromManager() {
    LiveGoalState state;
    void* goalMgr = g_lastGoalManager.load(std::memory_order_relaxed);
    if (!IsValidPtr(goalMgr)) return state;
    auto fn = old_GoalMgr_GetCurrentGoals;
    if (!fn) return state;
    void* arr = fn(goalMgr);
    if (!IsValidPtr(arr)) return state;
    uintptr_t length = *reinterpret_cast<uintptr_t*>(reinterpret_cast<uintptr_t>(arr) + AllOffsets::Il2CppArray_LengthOffset);
    if (length == 0 || length > 32) return state;
    void** items = reinterpret_cast<void**>(reinterpret_cast<uintptr_t>(arr) + AllOffsets::Il2CppArray_DataOffset);
    for (uintptr_t i = 0; i < length; ++i) {
        void* tuple = items[i];
        if (!IsValidPtr(tuple)) continue;
        int goalType  = *reinterpret_cast<int*>(reinterpret_cast<uintptr_t>(tuple) + AllOffsets::GoalTuple_GoalType_Offset);
        int leftCount = *reinterpret_cast<int*>(reinterpret_cast<uintptr_t>(tuple) + AllOffsets::GoalTuple_LeftCount_Offset);
        if (goalType <= 0) continue;
        state.remainingByType[goalType] = leftCount;
        state.hasLiveData = true;
    }
    return state;
}

inline int CheckBlockingGoalForExplosiveWin() {
    LiveGoalState live = ReadLiveGoalsFromManager();
    if (!live.hasLiveData) return 0;
    auto itBear = live.remainingByType.find(GoalTypes::Bear);
    if (itBear != live.remainingByType.end() && itBear->second > 0) return GoalTypes::Bear;
    auto itCoil = live.remainingByType.find(GoalTypes::Coil);
    if (itCoil != live.remainingByType.end() && itCoil->second > 0) return GoalTypes::Coil;
    auto itCoilCollect = live.remainingByType.find(GoalTypes::CoilCollect);
    if (itCoilCollect != live.remainingByType.end() && itCoilCollect->second > 0) return GoalTypes::CoilCollect;
    return 0;
}

inline void UpdateExplosiveWinPauseState() {
    if (!explosiveWin_Single.load()) {
        g_ExplosiveAutoPaused.store(false, std::memory_order_relaxed);
        g_ExplosivePauseReason.store(0, std::memory_order_relaxed);
        return;
    }
    int blockingGoal = CheckBlockingGoalForExplosiveWin();
    bool wasPaused   = g_ExplosiveAutoPaused.load(std::memory_order_relaxed);
    if (blockingGoal != 0) {
        if (!wasPaused || g_ExplosivePauseReason.load(std::memory_order_relaxed) != blockingGoal) {
            g_ExplosiveAutoPaused.store(true, std::memory_order_relaxed);
            g_ExplosivePauseReason.store(blockingGoal, std::memory_order_relaxed);
            if (blockingGoal == GoalTypes::Bear) {
                ModMenu::Notify("Combat", "Paused: Bear goal active", false);
            } else {
                ModMenu::Notify("Combat", "Paused: Coil goal active", false);
            }
        }
    } else if (wasPaused) {
        g_ExplosiveAutoPaused.store(false, std::memory_order_relaxed);
        g_ExplosivePauseReason.store(0, std::memory_order_relaxed);
        ModMenu::Notify("Combat", "Resumed: Explosive Win", true);
    }
}

namespace DynamicChaosColors {
    static std::mutex g_mutex;
    static std::mt19937 g_rng{std::random_device{}()};
    static std::vector<int> g_availableColors;
    static std::vector<int> g_shuffledBag;
    static size_t g_bagIndex = 0;
    static int g_currentColor = 1;
    static int g_sequenceCounter = 0;
    static int g_currentSequenceSize = 12;

    inline int RandomSeqSize() {
        std::uniform_int_distribution<int> dist(9, 15);
        return dist(g_rng);
    }

    inline void RefillAndShuffleBag() {
        g_shuffledBag = g_availableColors;
        if (g_shuffledBag.size() > 1) {
            std::shuffle(g_shuffledBag.begin(), g_shuffledBag.end(), g_rng);
        }
        g_bagIndex = 0;
    }

    inline void UpdateAvailableColors(const std::vector<int>& colors) {
        if (colors.empty()) return;
        if (colors != g_availableColors) {
            g_availableColors = colors;
            RefillAndShuffleBag();
            if (!g_shuffledBag.empty()) {
                g_currentColor = g_shuffledBag[g_bagIndex++];
            }
            g_sequenceCounter = 0;
            g_currentSequenceSize = RandomSeqSize();
        }
    }

    inline void TryReadColorsFromInstance(void* instance) {
        if (!IsValidPtr(instance)) return;
        std::vector<int> found;
        if (AllOffsets::Field_ColorsArray_Offset != 0) {
            void* arr = *reinterpret_cast<void**>(reinterpret_cast<uintptr_t>(instance) + AllOffsets::Field_ColorsArray_Offset);
            if (IsValidPtr(arr)) {
                int len = *reinterpret_cast<int*>(reinterpret_cast<uintptr_t>(arr) + AllOffsets::Il2CppArray_LengthOffset);
                if (len > 0 && len <= 10) {
                    int* data = reinterpret_cast<int*>(reinterpret_cast<uintptr_t>(arr) + AllOffsets::Il2CppArray_DataOffset);
                    for (int i = 0; i < len; ++i) {
                        if (data[i] >= 1 && data[i] <= 6) {
                            if (std::find(found.begin(), found.end(), data[i]) == found.end()) {
                                found.push_back(data[i]);
                            }
                        }
                    }
                }
            }
        }
        if (found.empty() && g_GetColors != nullptr) {
            void* listObj = g_GetColors(instance);
            if (IsValidPtr(listObj)) {
                int size = *reinterpret_cast<int*>(reinterpret_cast<uintptr_t>(listObj) + AllOffsets::List_SizeOffset);
                void* itemsArr = *reinterpret_cast<void**>(reinterpret_cast<uintptr_t>(listObj) + AllOffsets::List_ItemsOffset);
                if (size > 0 && size <= 10 && IsValidPtr(itemsArr)) {
                    int* data = reinterpret_cast<int*>(reinterpret_cast<uintptr_t>(itemsArr) + AllOffsets::Il2CppArray_DataOffset);
                    for (int i = 0; i < size; ++i) {
                        if (data[i] >= 1 && data[i] <= 6) {
                            if (std::find(found.begin(), found.end(), data[i]) == found.end()) {
                                found.push_back(data[i]);
                            }
                        }
                    }
                }
            }
        }
        if (!found.empty()) UpdateAvailableColors(found);
    }

    inline int GetNextColorItem(void* instance) {
        std::lock_guard<std::mutex> lock(g_mutex);
        TryReadColorsFromInstance(instance);
        if (g_availableColors.empty()) {
            g_availableColors = {1, 2, 3, 4};
            RefillAndShuffleBag();
            g_currentColor = g_shuffledBag[g_bagIndex++];
            g_currentSequenceSize = RandomSeqSize();
        }
        g_sequenceCounter++;
        if (g_sequenceCounter >= g_currentSequenceSize) {
            g_sequenceCounter = 0;
            g_currentSequenceSize = RandomSeqSize();
            if (g_bagIndex >= g_shuffledBag.size()) RefillAndShuffleBag();
            g_currentColor = g_shuffledBag[g_bagIndex++];
        }
        return g_currentColor;
    }
}

void* My_GoalMgr_GetCurrentGoals(void* instance) {
    if (IsValidPtr(instance)) g_lastGoalManager.store(instance, std::memory_order_relaxed);
    void* res = old_GoalMgr_GetCurrentGoals ? old_GoalMgr_GetCurrentGoals(instance) : nullptr;
    UpdateExplosiveWinPauseState();
    return res;
}

void My_ExplodeCurrentItem(void* instance, void* data) {
    UpdateExplosiveWinPauseState();
    bool canExplodeAll = explosiveWin_Single.load() && !g_ExplosiveAutoPaused.load(std::memory_order_relaxed);
    if (canExplodeAll && instance != nullptr && g_il2cppBase != 0) {
        uintptr_t explodeAllAddr = g_il2cppBase + AllOffsets::ExplodeAll;
        void (*explodeAll)(void*, void*) = (void (*)(void*, void*))explodeAllAddr;
        explodeAll(instance, data);
        return;
    }
    if (old_ExplodeCurrentItem) old_ExplodeCurrentItem(instance, data);
}

bool My_IsSwappable(void* instance) {
    bool result = old_IsSwappable ? old_IsSwappable(instance) : false;
    if (megaExplosion.load() && instance != nullptr && result && g_il2cppBase != 0) {
        uintptr_t increaseExplosionAddr = g_il2cppBase + AllOffsets::IncreaseExplosion;
        void (*increaseExplosion)(void*) = (void (*)(void*))increaseExplosionAddr;
        increaseExplosion(instance);
    }
    return result;
}

void My_TryExplode(void* instance, void* data) {
    if (tntRadiusEnabled.load() && instance != nullptr) {
        int* p = (int*)((uintptr_t)instance + AllOffsets::TntConfigOffset + AllOffsets::TntExplodeRadiusOff);
        if (p) *p = TNT_RADIUS_VALUE;
    }
    if (old_TryExplode) old_TryExplode(instance, data);
}

unsigned int GetRandomFillItem(void* instance, void* fillingCell) {
    unsigned int originalValue = old_GetRandomFillItem ? old_GetRandomFillItem(instance, fillingCell) : 0;
    if (enableChaosMode.load() && originalValue >= 1 && originalValue <= 6) {
        return static_cast<unsigned int>(DynamicChaosColors::GetNextColorItem(instance));
    }
    return originalValue;
}

int GetMyScore(void* instance, int index) {
    if (customTrainScore.load() && instance != nullptr) return trainScoreValue.load();
    return old_GetMyScore ? old_GetMyScore(instance, index) : 0;
}

bool IsStyledNameUnlocked(void* instance, int id) {
    if (enableUnlockToggle.load() && unlockMode.load() == 1 && instance != nullptr) return true;
    if (enableUnlockToggle.load() && unlockMode.load() == 2 && instance != nullptr) {
        if (old_AddNameStyle) old_AddNameStyle(instance, id, "");
        return true;
    }
    return old_IsStyledNameUnlocked ? old_IsStyledNameUnlocked(instance, id) : false;
}

bool IsFrameUnlocked(void* instance, int id) {
    if (enableUnlockToggle.load() && unlockMode.load() == 1 && instance != nullptr) return true;
    if (enableUnlockToggle.load() && unlockMode.load() == 2 && instance != nullptr) {
        if (old_AddFrame) old_AddFrame(instance, id, "");
        return true;
    }
    return old_IsFrameUnlocked ? old_IsFrameUnlocked(instance, id) : false;
}

bool IsBadgeUnlocked(void* instance, int id) {
    if (enableUnlockToggle.load() && unlockMode.load() == 1 && instance != nullptr) return true;
    if (enableUnlockToggle.load() && unlockMode.load() == 2 && instance != nullptr) {
        if (old_AddBadge) old_AddBadge(instance, id, "");
        return true;
    }
    return old_IsBadgeUnlocked ? old_IsBadgeUnlocked(instance, id) : false;
}

int get_DragonBallCount(void* instance) {
    if (maxDragonBalls.load()) return 50;
    return old_get_DragonBallCount ? old_get_DragonBallCount(instance) : 0;
}

int GetCardCount(void* instance, int setId, int cardId) {
    if (autoCompleteMode.load() == 1 && old_GetCardCount) {
        return old_GetCardCount(instance, setId, cardId) + 1;
    }
    return old_GetCardCount ? old_GetCardCount(instance, setId, cardId) : 0;
}

} // namespace

void RegisterFeatures() {
    ModMenu::SetConfig({
        .title = "Royal Match Mod",
        .subtitle = "v1.0.0 · ARM64",
        .pillText = "RM",
        .targetLib = "libil2cpp.so",
        .defaultTheme = 7,
        .defaultScaleIndex = 3,
        .defaultLayout = 1,
        .liquidGlass = true,
        .startOpen = true,
    });

    auto game = ModMenu::Tab("Game", WorkspaceUI::Icon::Tools);
    game.Category("CHAOS", "Game-breaking toggles")
        .Toggle("Chaos Mode", "تفعيل الدمار الشامل", false, [](bool on) {
            enableChaosMode.store(on);
        })
        .Toggle("Stunning Victory", "تكسير فوري بالمعزز", false, [](bool on) {
            explosiveWin_Single.store(on);
            if (!on) {
                g_ExplosiveAutoPaused.store(false);
                g_ExplosivePauseReason.store(0);
            } else {
                UpdateExplosiveWinPauseState();
            }
        })
        .Toggle("Mega Explosion", "قنبلة ساحقة", false, [](bool on) {
            megaExplosion.store(on);
        })
        .Toggle("Mega Explosion V2", "قنبلة ساحقة V2", false, [](bool on) {
            tntRadiusEnabled.store(on);
        });

    auto unlock = ModMenu::Tab("Unlock", WorkspaceUI::Icon::Menu);
    unlock.Category("UNLOCK", "فتح المحتويات")
        .Toggle("Unlock Content", "فتح المحتويات", false, [](bool on) {
            enableUnlockToggle.store(on);
            if (!on) unlockMode.store(0);
            else if (unlockMode.load() == 0) unlockMode.store(1);
        })
        .Combo("Unlock Mode", {"Off", "Temporary", "Permanent (Inject)"}, 0, [](int idx) {
            if (enableUnlockToggle.load()) unlockMode.store(idx);
        });

    auto cards = ModMenu::Tab("Cards", WorkspaceUI::Icon::Explorer);
    cards.Category("CARDS", "اكمال البطاقات")
        .Toggle("Auto Complete Cards", "اكمال البطاقات", false, [](bool on) {
            enableAutoCompleteToggle.store(on);
            if (!on) {
                autoCompleteMode.store(0);
            } else if (autoCompleteMode.load() == 0) {
                autoCompleteMode.store(1);
            }
        })
        .Combo("Card Mode", {"Off", "Auto", "Manual (Royal Pass)"}, 0, [](int idx) {
            if (enableAutoCompleteToggle.load()) autoCompleteMode.store(idx);
        })
        .Toggle("Dragon Balls", "نقاط عش التنين", false, [](bool on) {
            maxDragonBalls.store(on);
        });

    auto train = ModMenu::Tab("Train", WorkspaceUI::Icon::Tools);
    train.Category("TRAIN", "نتيجة القطار")
        .Toggle("Enable Direct Score", "تفعيل نتيجة مباشرة", false, [](bool on) {
            customTrainScore.store(on);
        })
        .InputInt("Set Train Score", 1000, [](int v) {
            if (customTrainScore.load()) trainScoreValue.store(v);
        });

    auto patches = ModMenu::Tab("Patches", WorkspaceUI::Icon::Menu);
    patches.Category("HEX PATCHES", "Royal Pass patches")
        .PatchToggle("Auto Reward Type", "libil2cpp.so",
                     AllOffsets::GetRewardType,
                     "80 04 80 D2 C0 03 5F D6")
        .PatchToggle("Auto IsStepClaimed", "libil2cpp.so",
                     AllOffsets::IsStepClaimed,
                     "00 00 80 52 C0 03 5F D6");

    ModMenu::OnGameReady([](uintptr_t libBase) {
        if (!libBase) return;
        g_il2cppBase = libBase;

        ModMemory::HookAddress(libBase + AllOffsets::GetRandomFillItem,
                               reinterpret_cast<void*>(GetRandomFillItem),
                               reinterpret_cast<void**>(&old_GetRandomFillItem));
        ModMemory::HookAddress(libBase + AllOffsets::ExplodeCurrentItem,
                               reinterpret_cast<void*>(My_ExplodeCurrentItem),
                               reinterpret_cast<void**>(&old_ExplodeCurrentItem));
        ModMemory::HookAddress(libBase + AllOffsets::IsSwappable,
                               reinterpret_cast<void*>(My_IsSwappable),
                               reinterpret_cast<void**>(&old_IsSwappable));
        ModMemory::HookAddress(libBase + AllOffsets::TntTryExplode,
                               reinterpret_cast<void*>(My_TryExplode),
                               reinterpret_cast<void**>(&old_TryExplode));
        ModMemory::HookAddress(libBase + AllOffsets::get_DragonBallCount,
                               reinterpret_cast<void*>(get_DragonBallCount),
                               reinterpret_cast<void**>(&old_get_DragonBallCount));
        ModMemory::HookAddress(libBase + AllOffsets::GetCardCount,
                               reinterpret_cast<void*>(GetCardCount),
                               reinterpret_cast<void**>(&old_GetCardCount));
        ModMemory::HookAddress(libBase + AllOffsets::IsStyledNameUnlocked,
                               reinterpret_cast<void*>(IsStyledNameUnlocked),
                               reinterpret_cast<void**>(&old_IsStyledNameUnlocked));
        ModMemory::HookAddress(libBase + AllOffsets::IsFrameUnlocked,
                               reinterpret_cast<void*>(IsFrameUnlocked),
                               reinterpret_cast<void**>(&old_IsFrameUnlocked));
        ModMemory::HookAddress(libBase + AllOffsets::IsBadgeUnlocked,
                               reinterpret_cast<void*>(IsBadgeUnlocked),
                               reinterpret_cast<void**>(&old_IsBadgeUnlocked));
        ModMemory::HookAddress(libBase + AllOffsets::GetMyScore,
                               reinterpret_cast<void*>(GetMyScore),
                               reinterpret_cast<void**>(&old_GetMyScore));
        ModMemory::HookAddress(libBase + AllOffsets::GoalManager_GetCurrentGoals,
                               reinterpret_cast<void*>(My_GoalMgr_GetCurrentGoals),
                               reinterpret_cast<void**>(&old_GoalMgr_GetCurrentGoals));

        old_IncreaseExplosion = (void (*)(void*))(libBase + AllOffsets::IncreaseExplosion);
        old_AddFrame          = (void (*)(void*, int, std::string))(libBase + AllOffsets::AddFrame);
        old_AddBadge          = (void (*)(void*, int, std::string))(libBase + AllOffsets::AddBadge);
        old_AddNameStyle      = (void (*)(void*, int, std::string))(libBase + AllOffsets::AddNameStyle);
        g_GetColors           = (void* (*)(void*))(libBase + AllOffsets::GetColors);
    });
}
