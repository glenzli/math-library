# 习题解答

## 第一章

<div data-mb-solution="ans-morph-fitch-two-topologies" data-mb-for="morph-fitch-two-topologies">

**练习 1.1。** 第一棵树的两个子组分别取状态 $0,1$，子组内成本均为零；根的集合是 $\{0,1\}$，分数为一。令根为 $0$，只令进入丙丁子组的边改变，就实现分数一。第二棵树的两个子组都遇到互斥集合 $\{0\}$ 与 $\{1\}$，各自产生一次改变，根集合仍为 $\{0,1\}$，但分数为二。令内部结点全取 $0$，在丙和丁所在的两条叶边各改变一次即实现最优。

</div>

<div data-mb-solution="ans-morph-fitch-ambiguous-leaf" data-mb-for="morph-fitch-ambiguous-leaf">

**练习 1.2。** 乙丙的亲结点先取交集 $\{1\}\cap\{0,1\}=\{1\}$，分数为零。甲允许 $\{0,1\}$ 时，根也取得交集 $\{1\}$，分数为零；全部标注为 $1$ 可以实现。甲改为只允许 $0$ 时，乙丙的亲结点结果不变，根改取并集 $\{0,1\}$，分数为一。根取 $1$ 时只在进入甲的边改变；根取 $0$ 时可在进入乙丙子组的边改变，然后令乙丙都取 $1$。

</div>

<div data-mb-solution="ans-morph-fitch-edge-subdivision" data-mb-for="morph-fitch-edge-subdivision">

**练习 1.3。** 先固定原边端点 $a,b$。若 $a=b$，新路径全取同一状态，最小代价零。若 $a\ne b$，从路径起点到终点至少一次改变，而取一段状态 $a$ 接一段状态 $b$ 可实现恰好一次；此时唯一需要选择发生改变的边，因此有 $k$ 个路径标注。在原顶点状态上再最小化时，与修改前相比其他边均未变化，路径的最小成本又恰好是原边成本，所以最小总成本不变。

</div>

<div data-mb-solution="ans-morph-fitch-distinct-observations" data-mb-for="morph-fitch-distinct-observations">

**练习 1.4。** 删除标注中两端状态不同的 $c$ 条边。每删去树中的一条边会使连通块数增加一，故剩下 $c+1$ 个连通块，每块沿路径状态不变。不同观测状态必落在不同连通块，给出 $q\le c+1$。三个叶子各有不同状态时，将所有内部顶点取为其中一片叶子的状态；只有通往另两片叶子的边改变，恰好两次，达到 $q-1$。

</div>

<div data-mb-solution="ans-morph-fitch-forced-root" data-mb-for="morph-fitch-forced-root">

**练习 1.5。** 设孩子为 $y,z$。由连接成本引理，$m_y+m_z\le A_v(a)\le m_y+m_z+2$，而 $m_v\ge m_y+m_z$；$A_v(a)\ge m_v$ 来自最小值的定义。因此差至多二。让两个孩子都是只允许状态 $1$ 的叶子，固定 $v=0$ 时两条边都改变，而 $v=1$ 时成本零，差正好二。叶子自身可能禁止 $a$，此时 $A_v(a)=+\infty$，没有有限上界。

</div>

## 第二章

<div data-mb-solution="ans-morph-sankoff-three-leaves" data-mb-for="morph-sankoff-three-leaves">

**练习 2.1。** 乙丙子组的亲结点取 $0$ 时两叶不变，取 $1$ 时失去两次，表为 $(0,2)$。根取 $0$ 时甲的边增加二、乙丙项为 $\min(0,2+2)=0$；根取 $1$ 时甲的边不变、乙丙项为 $\min(1+0,2)=1$。根表为 $(2,1)$，最优选根 $1$、乙丙亲结点 $0$，只在进入该组的边付一。

</div>

<div data-mb-solution="ans-morph-sankoff-count-ties" data-mb-for="morph-sankoff-count-ties">

**练习 2.2。** 甲乙亲结点取 $0$ 时只在进入甲的边付一，乙必须取 $0$；取 $1$ 时两条边免费，乙必须取 $1$。子树表为 $(1,0)$，两个条件实现数各为一。根取 $0$ 时，丁成本零，甲乙子树可选择亲结点 $0$（组内付一）或 $1$（连接边付一），两种。根取 $1$ 时，丁边成本一，甲乙亲结点只能选 $1$ 达到分支成本零，只有一种。因此全树分数一，共三种最优标注。

</div>

<div data-mb-solution="ans-morph-sankoff-orient-root" data-mb-for="morph-sankoff-orient-root">

**练习 2.3。** 以 $u$ 为根，结点 $v$ 的表为 $(8,0)$。根取 $0$ 时最少花 $\min(8,4)=4$；根取 $1$ 时通向两个 $0$ 叶子的边各花一，通向 $v$ 可免费，总代价二。以 $v$ 为根，结点 $u$ 的表为 $(0,2)$。根取 $0$ 时通往两个 $1$ 叶子的边各花四，进入 $u$ 可免费，总代价八；根取 $1$ 时两片 $1$ 叶免费，进入 $u$ 的最小代价为 $\min(1,2)=1$。两种根位置的最优分数分别为二和一。

</div>

<div data-mb-solution="ans-morph-sankoff-additive-characters" data-mb-for="morph-sankoff-additive-characters">

**练习 2.4。** 设两性状各自成本最小值为 $m_1,m_2$，权重为 $w_1,w_2>0$，最优标注数为 $n_1,n_2$。每个组合的代价至少为 $w_1m_1+w_2m_2$，分别取到两个最小值后可组合，故下界可达。因为权重严格为正，任何一项超出其最小值都会增大总代价，故最优解恰为两个最优集合的笛卡尔积，数目为 $n_1n_2$。若某权重为零，则该性状可以取非最优解，计数一般会改变。

</div>

<div data-mb-solution="ans-morph-sankoff-zero-cost-count" data-mb-for="morph-sankoff-zero-cost-count">

**练习 2.5。** 所有可行标注都达到零成本，各内部状态独立有 $q$ 种选择，故总数为 $q^i\prod_{v\text{ 叶}}|L_v|$。从递推看，每个孩子的实现集合包含它的所有可行根状态，孩子内相加给出该子树的全部可行标注数，跨孩子相乘后再乘内部结点的 $q$ 个状态，恰好得到同式。如果 $q=2$ 且每个叶状态均允许，总数为 $2^{|V(T)|}$；写出这个数只需 $|V(T)|+1$ 个二进制位，但逐一输出标注至少要输出 $2^{|V(T)|}$ 项。

</div>
