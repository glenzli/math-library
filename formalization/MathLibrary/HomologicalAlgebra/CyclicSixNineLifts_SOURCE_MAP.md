# All lifts of the mod-six to mod-nine morphism and their explicit chain homotopies

- Exact source: [books/homological-algebra/04_projective_and_injective_resolutions.md:118–122](../../../books/homological-algebra/04_projective_and_injective_resolutions.md#L118-L122), SHA256 `1bc2a0ede78e9dd734f87d1d583550e5c2824a9eb43efd14eb58126c492c368a`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:117–121](../../../books/homological-algebra/SOLUTIONS.md#L117-L121), SHA256 `cd40a86be5a390c9afccad617ceb04bc79dbf87654322ef4cab0cce63834da43`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and Chapter 4 context 5–55 byte-identical in current source.
- Context SHA256: `0bec1e414409ef0051b50f45fcce723eacaf13bc9365c5f5d248c58e894ad745`.

## Mathematical scope

精确原题118–122、题解117–121和第四章投射分解上下文5–55在固定HEAD、独立数学审核 R01树 29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6 和当前逐字一致。P 复用已发布的真实两项自由 ProjectiveResolution（P_d、P_outside、augmentation_zero 核证实际微分、余项和真正增广）；P6、P9 是真实模六、模九分解。augMap 由实际循环整数短正合列余核泛性质降下，augMap_apply 核证任意整数代表 x 确实映到 [3x]_9。liftFamily 是每个整数 k 的真链映射，family_f0/f1 精确给出 3+9k 和 2+6k，baseLift_f0/f1 直接核证 k=0 时3、2；liftFamily_commutes 核证真增广方块。int_map_mul 把任意整数模自映射化为它在1上的乘数；lift_coefficients 从任意实际提升的增广方块在1上得 a≡3 mod9、链交换条件得9b=6a，以整数算术证明所有乘数正好 3+9k,2+6k。lift_classification 证明实际链映射全局等于且唯一属于该族，非只给存在例。liftsHomotopy 是两个族成员的真 Mathlib Homotopy，homotopy_at_zero 与 homotopy_elsewhere 核证仅 h0=乘(k-l)、其余全零；两个次数的同伦等式按实际乘法验证。allLiftsHomotopy 传递到两任意实际提升，至此完整原题与配对答案；未复刻已有一般投射分解比较定理。已发布依赖 HEAD/live SHA256一致：{'FlatModules': 'a837af486c9ac5dfe572754df61c5762ae30d77b76b7017d1774933bf52d9e0b', 'IntegerResolutions': '5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898'}。

## Verification

All 31 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
