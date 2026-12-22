# 第四章　连通分次的反极与洗牌对偶

上一章的本原元只有两个余乘项，反极因此直接等于取负。把两个本原元相乘，就出现两个真正的交叉项。不过，这两个交叉项的每个因子都比原乘积短。这提供了一种不用猜反极的办法：先处理短的项，再把它们代回长的项。

当代数有一个合适的次数，而且零次只有标量时，这个过程每次都会降低次数。然后把逐次有限维的空间取对偶，还能把两种很不同的操作对应起来：一边是把字串接起来，以及按任意位置分成两组；另一边是把字洗牌，以及只在一个位置切开。

## 4.1 每个非平凡拆分都降次数

**定义 4.1（连通分次双代数）。** 双代数 $H$ 若有非负整数分次 $H=\bigoplus_{n\ge0}H_n$，并且
$$
H_0=k1,\quad H_iH_j\subseteq H_{i+j},\quad
\Delta(H_n)\subseteq\bigoplus_{i+j=n}H_i\otimes H_j,\quad
\varepsilon(H_n)=0\quad(n>0),
$$
则称为**连通分次双代数**。这里「连通」指零次分量恰由单位生成，不是拓扑性质。直和约定意味着每个元素只有有限多个非零齐次分量。

**引理 4.2（约化余乘）。** 若 $x\in H_n$、$n>0$，则
$$
\Delta(x)=x\otimes1+1\otimes x+\widetilde\Delta(x),\qquad
\widetilde\Delta(x)\in\bigoplus_{\substack{i+j=n\\i,j>0}} H_i\otimes H_j .
$$

**证明。** 由 $H_0=k1$，左侧的两个极端分次分量分别可写为 $a\otimes1$ 和 $1\otimes b$。将 $\operatorname{id}\otimes\varepsilon$ 作用到 $\Delta(x)$ 上时，只有右次数为零的一项留下，且余单位公理要求结果为 $x$，故 $a=x$。同理，$\varepsilon\otimes\operatorname{id}$ 只保留左次数为零的一项，给出 $b=x$。余下两侧次数都为正，因而各自严格小于 $n$。

## 4.2 有限的卷积几何级数

记第二章的卷积单位为 $u=\eta\circ\varepsilon$，令 $J=\operatorname{id}_H-u$。卷积中用 $J^{*0}=u$、$J^{*(r+1)}=J^{*r}*J$。所以 $J$ 在 $H_0$ 上为零，在每个正次数分量上是恒等映射。

**定理 4.3（连通分次给出反极）。** 任意连通分次双代数都具有唯一的反极，且反极保持分次。它由下式给出：
$$
S(x)=\sum_{r=0}^{n}(-1)^r J^{*r}(x)\qquad(x\in H_n).
$$
若 $n>0$ 且 $\widetilde\Delta(x)=\sum x'\otimes x''$，以正次数的齐次纯张量表示，则
$$
S(x)=-x-\sum S(x')x''=-x-\sum x' S(x'').
$$

**证明。** 先证明 $J^{*r}$ 在所有次数小于 $r$ 的分量上为零。$r=1$ 来自 $J(H_0)=0$。若结论对 $r$ 成立，取 $n<r+1$，在次数 $(i,j)$ 的余乘项上检验 $J^{*r}*J$，其中 $i+j=n$。若 $j=0$，右因子被 $J$ 消去；若 $j>0$，则 $i<r$，左因子被 $J^{*r}$ 消去。故结论对 $r+1$ 成立。

于是所给有限和定义了各 $H_n$ 上的线性映射，并可线性延拓到直和。记 $S_N=\sum_{r=0}^{N}(-1)^r J^{*r}$。因为 $S_N$ 是 $J$ 的卷积多项式、$\operatorname{id}=u+J$，乘任一侧都望远镜消去，得到
$$
S_N*(u+J)=(u+J)*S_N=u+(-1)^N J^{*(N+1)}.
$$
在 $H_n$ 上取 $N=n$，末项为零。又因 $\Delta(H_n)$ 的两侧次数都不超过 $n$，且 $S_n$ 与 $S$ 在这些分量上一致，因此在此式中用 $S$ 代替 $S_n$ 不改变 $H_n$ 上的值。结论就是两条反极等式。由第二章命题 2.5，反极唯一。$J,u$ 保持分次，卷积也保持这一性质，因为拆开的次数相加、乘回去仍是原次数，故 $S$ 保持分次。

对 $x$ 的约化余乘应用两条反极等式，利用 $S(1)=1$、$\varepsilon(x)=0$ 和引理 4.2，逐一移项得到两种递推式。每项中需要求反极的因子都比 $x$ 次数低，所以递推从 $S(1)=1$ 出发会在有限步终止。卷积和的更一般写法通常称为 Takeuchi 公式；参见 [Grinberg–Reiner《Hopf Algebras in Combinatorics》的连通分次情形](https://sites.math.washington.edu/~billey/colombia/references/Grinberg.Reiner.HopfComb.pdf#page=11)。

例如若 $a,b$ 都是正次数本原元，则 $\widetilde\Delta(ab)=a\otimes b+b\otimes a$。用左递推，
$$
S(ab)=-ab-S(a)b-S(b)a=-ab+ab+ba=ba.
$$
这里的倒序不是一开始定下的算法，而是两个交叉项参与抵消后的结果。

## 4.3 张量代数：按位置分选而不是对半切开

设 $V$ 为 $k$-向量空间，取张量代数 $T(V)=\bigoplus_{n\ge0}V^{\otimes n}$，用串接相乘，以空字为单位。任何线性映射 $V\to A$（$A$ 为含幺结合代数）唯一保幺延拓到 $T(V)$：在纯张量上按字序相乘各个像，由多线性延拓到各次数，再对直和相加。唯一性来自纯张量都是生成向量的乘积。

**命题 4.4（张量代数的本原余乘）。** 按字长分次，令 $V$ 中的所有向量本原，使 $\Delta,\varepsilon$ 依代数同态延拓。则 $T(V)$ 是连通分次 Hopf 代数。对 $w=v_1\cdots v_n$，
$$
\Delta(w)=\sum_{I\subseteq[n]}v_I\otimes v_{[n]\setminus I},\qquad
S(w)=(-1)^n v_n\cdots v_1.
$$
其中 $v_I$ 按原指标递增顺序串接，空集合给空字。

**证明。** 在每个生成向量 $v$ 上取 $\Delta(v)=v\otimes1+1\otimes v$、$\varepsilon(v)=0$。由上面的延拓性质，这两张映射是保幺代数同态。要检验余结合律，只需在 $V$ 上比较两个从 $T(V)$ 到三重张量积的代数同态；两边在 $v$ 上都是
$$
v\otimes1\otimes1+1\otimes v\otimes1+1\otimes1\otimes v .
$$
取余单位的两条等式也都是代数同态之间的等式，并且在 $v$ 上都给回 $v$。故得到双代数。零次是空字张成的直线，保分次来自生成向量的次数为一且余乘拆成 $(1,0)$、$(0,1)$ 两项，因此定理 4.3 给出反极。

在 $\Delta(v_1)\cdots\Delta(v_n)$ 中，每个位置独立选去左边还是去右边。选择去左边的位置为 $I$，则张量积乘法保持各边内的先后顺序，给出式中的一项。最后 $S(v_i)=-v_i$，由第二章命题 2.10 的反乘法性，逐因子反转次序就得到带符号的逆序字。空字得到 $S(1)=1$，两式也都包含 $n=0$。

例如 $\Delta(abc)$ 中出现 $b\otimes ac$。若只在一个位置把字切成前缀与后缀，就不会得到这项。在下一节，切成前缀和后缀会出现在另一套余乘里，不是这里的本原余乘。

## 4.4 逐次取对偶：分选变洗牌，串接变切开

**定理 4.5（分次对偶）。** 若连通分次双代数 $H$ 的每个 $H_n$ 都有限维，定义**分次对偶** $H^{\vee}_{\mathrm{gr}}=\bigoplus_{n\ge0}(H_n)^*$。将齐次对偶函数视为在其他次数上取零，记自然配对为 $\langle f,x\rangle=f(x)$。用
$$
\langle f g,x\rangle=\langle f\otimes g,\Delta x\rangle,\qquad
\langle\Delta^\vee f,a\otimes b\rangle=\langle f,ab\rangle
$$
定义乘法与余乘。其单位是 $\varepsilon\in(H_0)^*$，余单位是 $f\mapsto f(1)$，反极为 $S^\vee(f)=f\circ S$。这些数据构成连通分次 Hopf 代数。这里不把无穷多个次数上同时非零的函数纳入分次对偶。

**证明。** 齐次 $f,g$ 的乘积只在两次数的和上非零。若 $f$ 次数为 $n$，第二个公式只在 $a,b$ 次数相加为 $n$ 时可能有值。这样的 $(i,j)$ 只有有限对，且有限维给出 $(H_i\otimes H_j)^*\cong H_i^*\otimes H_j^*$。因此公式确实给出分次对偶内部的乘积，以及其普通张量积中的余乘；各配对均能区分元素。

对三个对偶函数的乘积作配对，两种括号次序分别等于将 $f\otimes g\otimes h$ 与 $(\Delta\otimes\operatorname{id})\Delta x$、$(\operatorname{id}\otimes\Delta)\Delta x$ 配对，由 $H$ 的余结合性二者相等。对三重张量上的余乘作配对，两种次序比较 $f((ab)c)$ 与 $f(a(bc))$，由结合性相等。用原来 $\varepsilon$ 的余单位等式得到新乘法的单位，用原来 $1$ 的单位等式得到新余乘的余单位。

为核对相容性，把 $\Delta a,\Delta b$ 分别写成有限和 $\sum a'\otimes a''$ 和 $\sum b'\otimes b''$。则
$$
\langle\Delta^\vee(fg),a\otimes b\rangle
=\langle f\otimes g,\Delta(ab)\rangle
=\sum \langle f,a'b'\rangle\,\langle g,a''b''\rangle.
$$
使用定义分别展开 $\Delta^\vee f$、$\Delta^\vee g$ 的配对，右式就是 $\langle(\Delta^\vee f)(\Delta^\vee g),a\otimes b\rangle$。又因 $\varepsilon(ab)=\varepsilon(a)\varepsilon(b)$，新余乘把新单位送到其张量平方；因 $\Delta(1)=1\otimes1$，新余单位保乘法，并在新单位处取 $1$。故得到连通分次双代数。

由于 $S$ 保持分次，$f\circ S$ 仍在分次对偶内。将分次对偶中的左反极式与 $x$ 配对，用两条定义把它还原为 $\langle f,\sum S(x')x''\rangle=f(1)\varepsilon(x)$，这里 $\Delta(x)=\sum x'\otimes x''$。这正是对偶卷积单位的值；右反极式同样还原为 $\langle f,\sum x'S(x'')\rangle=f(1)\varepsilon(x)$。因此所给地图确为反极。

**例题 4.6（洗牌与切分的计算）。** 设 $V$ 有有限基，对张量代数取该基构成的字基。把一个字 $w$ 的对偶基元记为 $w^\vee$。证明 $u^\vee v^\vee$ 的系数由保持两字各自顺序的洗牌给出；求 $\Delta^\vee(w^\vee)$。

**解。** 令 $w$ 为任一测试字。乘积在 $w$ 上的值，根据命题 4.4，等于使 $w_I=u$、$w_{[n]\setminus I}=v$ 的位置集合 $I$ 的数目，在底域内计数。这恰是保持 $u,v$ 各自顺序把它们交织成 $w$ 的方法数。若有重复字母，不同方法可能产生同一个字，要把这些次数相加。另一方面，$\Delta^\vee(w^\vee)$ 在 $u\otimes v$ 上的取值为 $w^\vee(uv)$，它恰在串接等于 $w$ 时为 $1$。故
$$
\Delta^\vee(w^\vee)=\sum_{w=uv}u^\vee\otimes v^\vee ,
$$
和式枚举每个切口，包括左边或右边为空字的情形。例中 $\Delta^\vee((ab)^\vee)=\varnothing^\vee\otimes(ab)^\vee+a^\vee\otimes b^\vee+(ab)^\vee\otimes\varnothing^\vee$，其中 $\varnothing$ 记空字。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1。** 设 $a,b,c$ 是连通分次 Hopf 代数中三个正次数齐次本原元。写出 $\widetilde\Delta(abc)$，再仅用定理 4.3 的左递推计算 $S(abc)$，不要直接使用反乘法性。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2。** 在 $k[t]$ 上改用 $\Delta(t)=t\otimes t$、$\varepsilon(t)=1$。验证它是双代数而不是 Hopf 代数，并指出为什么多项式通常的次数不满足定义 4.1。若把 $t$ 变成可逆，即用 $k[t,t^{-1}]$，求反极。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3。** 令 $d\ge2$，考虑第三章以 $t$ 为本原元的 $k[t]$。判定何时可把此 Hopf 结构传给商 $k[t]/(t^d)$，并给出可行情形下各 $t^j$ 的反极公式。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4。** 在由两个基字母 $a,b$ 构成的洗牌 Hopf 代数中，计算 $(ab)^\vee a^\vee$、$(ab)^\vee(ab)^\vee$、$\Delta^\vee((aab)^\vee)$ 和 $S^\vee((aab)^\vee)$。指出在特征二时这两个乘积分别变成什么。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5。** 取第三章的本原多项式 Hopf 代数 $k[t]$，令 $e_n$ 为 $t^n$ 的分次对偶基。计算 $e_i e_j$、$\Delta^\vee e_n$ 与 $S^\vee e_n$。证明在特征零时此分次对偶同构于普通多项式 Hopf 代数，而在特征 $p>0$ 时它并不与普通多项式代数同构。

</div>
