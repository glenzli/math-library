# Club-shooting 泛型并集的闭无界性：形式化来源

- [稳定锚文稿](../../source-anchors/book-club-shooting-union/01-club-shooting-union.md) 与 [独立来源索引](../../source-anchors/book-club-shooting-union/club-shooting-union.jsonl)。
- `MathLibrary.Logic.ClubShootingUnion.generic_union_club` 对应《逻辑与集合论》第27章引理27.2，证明真实末端条件的泛型滤子的载体并集在指定序数截止内闭无界，且包含于 S。源文第17–21行及 SHA 与此前独立审核冻结记录一致。未发现本定理在 Mathlib/现有项目的直接实现；这不是重复 Club 的一般定义或此前驻集交定理。
- `Condition θ S` 的真实载体是序数集合，要求实际可数，包含于 S，严格处于 θ 下，且闭于 θ 以下的非零极限点，空或有最大元。非空有最大元恰为源文闭有界条件的性质。闭性由序数下方共尾见证定义，不把所有任意上确界视为新极限点。加强 `EndExt q p` 要求原载体包含以及原成员以下初段不变；证明其对非空条件精确等价于 q∩Iic(max p)=p，而非仅使用集合包含。
- 定义实际的末端插点 append；证明插入后仍可数、S 内、在 θ 下、有最大元且闭，并证明真正的 EndExt。任给 α<θ，由 p 空或有最大元取现有点与 α 的共同上界 β<θ，使用 S 无界取得更大点并插入。故实际尾条件集合 Tail α 在允许族 P 中稠密。泛型滤子非空、P 内、向弱闭且向强有向，并确实遇到所有旧稠密要求。对任何 p∈G 及 a∈p，若并集的 b≤a 来自另一个 q，则共同加强 r 属于 G 且是 p 的末端延长，必有 b∈p。逐项证明真实并集在 a 下的初段等于 p 的初段。由尾端稠密得到并集无界和每个极限点上方的固定初段，用条件闭性推出并集闭性；S 包含和 θ 截止直接由所有成员条件。
- 语义边界：源文旧基模型的 κ=ω₁^M，在外部未必是外部不可数基数。因此以任意真正序数 θ 为截止，显式允许旧条件族 P 是外部实际条件的子族，并假定 P 对本证明需要的末端单点插入封闭、旧集合族含实际尾端要求。S 在旧模型中的驻性给出本证明只需的无界性；采用无界性作为明确前提（无需任何额外外部不可数假设）。不机械构建 M⊨ZFC 或从其公理导出这些旧族内部集合闭包，不声明泛型滤子存在、可数分配性、不添实数、迫使扩张或相对一致性。给定实际泛型滤子后不假设并集的闭性、无界性或任何初段结论。
- 固定修订 a5100d5f45bcba3bda315999df2313a17dbf04b6。复现：`lake build MathLibrary.Logic.ClubShootingUnion` 及 `python3 verify_sources.py --index source-anchors/book-club-shooting-union/club-shooting-union.jsonl`（formalization 根目录）。本批不改共享聚合或旧模块。
