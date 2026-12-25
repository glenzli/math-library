# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 按定义 1.4，若 $[a,b]=[c,d]$，则有一个共同加数 $t\in\mathbb N^2$。在每个坐标上把见证等式看成整数等式，消去 $t_i$ 并移项，得到 $a_i-b_i=c_i-d_i$。反过来，若这两个坐标的差各自相等，交叉相加便给出 $a+d=c+b$，于是可以取 $t=(0,0)$。所以整数坐标差完全确定差类。

写 $k_i=a_i-b_i$。取 $a'_i=\max(k_i,0)$、$b'_i=\max(-k_i,0)$，则 $(a',b')$ 的坐标差不变，并且每个坐标至少有一边为零。若 $k_i>0$，分量 $a'_i$ 必须大于 $b'_i$，于是必须是 $b'_i=0$、$a'_i=k_i$；若 $k_i<0$，则必须是 $a'_i=0$、$b'_i=-k_i$；若 $k_i=0$，两边相等且至少一边为零，故两边都为零。这证明了唯一性。

$x$ 的坐标差为 $(2,-3)$，所求代表是 $((2,0),(0,3))$。由命题 1.7，$x+y=[(3,6),(4,5)]$，坐标差为 $(-1,1)$，所求代表是 $((0,1),(1,0))$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 若 $M$ 满足消去律，定义 1.4 中的等式可以消去 $t$，而任何交叉和相等的两对又可以取 $t=0$。所以 $\approx$ 与 $\sim$ 是同一个关系，由命题 1.5 知它有传递性。

反过来，假设 $\approx$ 具有传递性。给定 $a+t=b+t$，有
$$
(a,0)\approx(a+t,t),\qquad (a+t,t)\approx(b,0).
$$
第一个关系的两个交叉和都是 $a+t$，第二个关系的两个交叉和是 $a+t$ 和 $b+t$。传递性给出 $(a,0)\approx(b,0)$，这就是说 $a=b$。因此 $M$ 满足消去律。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 逐分量运算使定义 1.2 的公理在两个分量上分别成立，零元为 $(0,0)$。等式
$$
(0,0)+(0,e)=(0,e)+(0,e)
$$
成立，但 $(0,0)\ne(0,e)$，所以 $M$ 不满足消去律。

取幺半群同态 $f\colon M\to\mathbb Z$，$f(n,u)=n$。它保加法和零元，因为只取第一分量。定理 1.9 给出
$$
\overline f([(m,u),(n,v)])=m-n.
$$
根据例题 1.11，每个整数都是 $m-n$，所以取第二分量都为 $0$ 就能找到原像。若 $[(m,u),(n,v)]$ 与 $[(p,r),(q,s)]$ 的像相同，则 $m+q=p+n$。在定义 1.4 中取共同加数 $t=(0,e)$：两个交叉和加上 $t$ 后，第一分量分别为 $m+q$ 和 $p+n$，第二分量都为 $e$。故这两个差类相等，$\overline f$ 也是单射。因此它给出所求的群同构，且 $\overline f(\iota_M(n,u))=n$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 对非负整数 $n$，以 $nu$ 表示 $n$ 个 $u$ 的和，约定 $0u=0$。定义 $f(\langle V\rangle)=(\dim_F V)u$。同构空间具有相同维数，故该公式只依赖于类型。零空间被送到零元；例题 1.12 的维数加法公式和 $(m+n)u=mu+nu$ 保证它保加法。又因 $\dim_F F=1$，它把 $\langle F\rangle$ 送到 $u$。

若另一个同态也把 $\langle F\rangle$ 送到 $u$，则它在 $\langle F^0\rangle$ 上必须取值 $0$。由于 $\langle F^{n+1}\rangle=\langle F^n\rangle+\langle F\rangle$，依次可知它在 $\langle F^n\rangle$ 上必须取值 $nu$。例题 1.12 表明这些类型已穷尽 $M_F$，所以 $f$ 唯一。由定理 1.9，
$$
\overline f([\langle V\rangle,\langle W\rangle])
=(\dim_F V)u-(\dim_F W)u.
$$

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 由命题 1.8，$\iota_M(a)=[0,0]$ 当且仅当存在 $t\in M$ 使 $a+t=0+t=t$。若 $G(M)$ 是零群，这个条件对每个 $a$ 都成立。反过来，若它对每个 $a$ 都成立，则每个 $\iota_M(a)$ 都是零元，而命题 1.8 表明每个差类都是两个这样的像之差，因此 $G(M)$ 是零群。

若 $M$ 有限，列出其全部元素 $a_1,\ldots,a_r$，为每个 $a_i$ 选一个满足 $a_i+t_i=t_i$ 的 $t_i$。取 $t=t_1+\cdots+t_r$。对任意 $i$，用结合律和交换律把 $a_i$ 与 $t_i$ 放在一起先加，得到
$$
a_i+t=(a_i+t_i)+\sum_{j\ne i}t_j=t_i+\sum_{j\ne i}t_j=t,
$$
其中空和为 $0$。所以同一个 $t$ 对所有元素都适用。

无限情形下，取 $M$ 为 $\mathbb N$ 的所有有限子集，以并集为加法，空集为零元。有限集的并仍有限；并集的成员资格只取决于是否属于至少一个加数，所以交换律和结合律成立，取并空集也不改变原集合。对每个有限集 $S$，取 $t=S$ 即有 $S\cup t=t$，故其 Grothendieck 群是零群。但任给一个有限集 $T$，都可选 $n\in\mathbb N\setminus T$，此时 $\{n\}\cup T\ne T$。因此没有一个对所有元素都适用的 $t$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 若 $r$ 来自向量丛，定义 2.1 的局部平凡化使得 $r$ 在 $0$ 的某个邻域内恒取 $r(0)$。每个这样的邻域都含有足够靠后的 $1/n$，故题给条件必要。反过来，各 $1/n$ 是孤立点，在 $0$ 附近又由题给条件保证局部常值，所以每个秩水平集 $X_d=\{x:r(x)=d\}$ 都开。取总空间为
$$
\bigsqcup_{d:\,X_d\ne\varnothing} X_d\times\mathbb F^d,
$$
赋以不交并拓扑并投影到 $X$。各块给出所需平凡化，秩函数是 $r$。

$X$ 的连通分支都是单点：若 $x<y$ 是 $X$ 的不同点，可取 $c\in(x,y)\setminus X$，用 $X\cap(-\infty,c)$ 与 $X\cap(c,\infty)$ 将二者分开。于是 $r(0)=0$、$r(1/n)=1$ 是有界且在每个分支上恒定的函数，却在 $0$ 处不局部常值，不能是向量丛的秩函数。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 每个 $x_i$ 都是开点，所以一个丛分成若干开块 $E_{x_i}$；选取每个纤维的线性坐标，即得丛同构到 $\bigsqcup_i\{x_i\}\times\mathbb F^{d_i}$，其中 $d_i$ 是第 $i$ 个纤维的维数。每组非负整数 $(d_1,\ldots,d_m)$ 都能这样实现，并由逐点维数保同构可知没有重复。直和逐点加秩，因此 $V_{\mathbb F}(X)\cong\mathbb N_0^m$ 作为交换幺半群。

在定义 2.8 的关系中，对 $\mathbb N_0^m$ 可以逐点消去辅助元 $u$。于是形式差对 $(a,b)$ 和 $(c,d)$ 等价恰在 $a-b=c-d$ 时，且每个整数元组都能写成两个非负元组之差。逐点秩差给出所求群同构，实际丛的像恰是非负元组。若 $m=0$，唯一元组是空元组，构造仍给出零群。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 若把交叉和相等写成关系 $R$，则 $(0,0)R(\infty,\infty)$ 且 $(\infty,\infty)R(1,0)$，因为在这两次比较中，两边的和都是 $\infty$。但 $(0,0)\,R\,(1,0)$ 不成立：两边分别为 $0$ 和 $1$。故 $R$ 不传递。

在群完成的关系中，任取 $(a,b),(c,d)$，用辅助元 $u=\infty$，就有 $a+d+u=c+b+u=\infty$。故所有形式差对给出同一个类，群完成是零群。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 固定底点后，每个 $L\oplus L$ 的向量可写成 $([t,v_1],[t,v_2])$，记 $v=(v_1,v_2)^T$。在端点，表示 $(0,v)$ 和 $(1,-v)$ 表示同一向量。取连续旋转矩阵
$$
A(t)=
\begin{pmatrix}
\cos(\pi t)&-\sin(\pi t)\\
\sin(\pi t)&\cos(\pi t)
\end{pmatrix}.
$$
$A(1)(-v)=A(0)v$，故把该向量送到 $([t],A(t)v)$ 与端点表示无关。映射逐纤维线性双射。在不含接缝的平凡化图里它的矩阵是 $A(t)$；在例题 2.7 的接缝图中，两侧的矩阵是 $A(s)$ 与 $-A(1+s)$，在 $s=0$ 的极限一致。其连续性由命题 2.2 的矩阵判据可知，因此它是到 $\varepsilon_{S^1}^2$ 的丛同构。

对复线丛将 $A(t)$ 换成乘以 $e^{i\pi t}$ 的复线性映射。仍有 $A(1)(-v)=A(0)v$，接缝上的同一检验给出到 $\varepsilon_{S^1}^1$ 的复丛同构。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 假设存在所述实丛同构。将其沿 $t\mapsto[t]$ 写成区间坐标中的矩阵 $A(t)$，则 $A(t)\in\mathrm{GL}_{k+1}(\mathbb R)$。各列是在 $L$ 的区间表示与其余分量的常值基向量下取值所得，故连续，包括左右端点的单侧连续。设 $D=\operatorname{diag}(-1,1,\ldots,1)$。在源丛中，$(0,v)$ 与 $(1,Dv)$ 表示同一个向量；目标是平凡丛，故二者必须满足 $A(0)v=A(1)Dv$，对每个 $v$ 都成立。于是
$$
\det A(0)=\det A(1)\det D=-\det A(1).
$$
然而 $\det A(t)$ 是闭区间上连续且处处非零的实函数，不能在两端异号。矛盾说明这样的同构不存在；$k=0$ 时同一个论证也适用。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 的题解。** 以 $f_1,f_2$ 的坐标列为两列，转换矩阵为
$$
G=\begin{pmatrix}1&b\\ a&1\end{pmatrix},\qquad \det G=1-ab.
$$
两个新截面在每点成基，当且仅当 $1-a(x)b(x)\ne 0$ 对所有 $x\in U$ 成立。满足此条件时，$G$ 的逆矩阵也连续，所以两个截面确实给出局部平凡化。若条件在某一点失败，两个截面在那一点线性相关，便不是 $U$ 上的标架。

由命题 3.5 的式 (3.2)，$f_1\wedge f_2=(1-ab)e_1\wedge e_2$。所以在底点 $x$，坐标从 $f_1\wedge f_2$ 换到 $e_1\wedge e_2$ 后为 $(1-a(x)b(x))t$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 的题解。** 在一个共同平凡邻域上，取 $E,F$ 的有序标架，记其最高外积为 $\omega_E,\omega_F$。按命题 3.6，$D_{E,F}$ 将 $\omega_E\otimes\omega_F$ 送到先列出 $E$ 的向量、再列出 $F$ 的向量所得的外积。施加 $\det(\sigma)$ 后，这些向量分别进入 $F\oplus E$ 的第二、第一项，但外积中的先后顺序不变。

另一条路径先交换张量因子，再用 $D_{F,E}$，得到的是先列出 $F$ 的向量、再列出 $E$ 的向量的外积。从一种顺序换到另一种，每个 $E$ 的向量要越过 $s$ 个 $F$ 的向量，一共进行 $rs$ 次相邻交换。外积每交换一次就变号，故 $c=(-1)^{rs}$。两条路径在每个纤维的一组基上的比较决定了整个映射。若一方秩为零，按定义 3.4 它的最高外积是空外积 $1$；没有向量需要交换，因子就是 $1$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 的题解。** 由命题 3.2，两个类相等给出 $\operatorname{rk}E+1=\operatorname{rk}F+1$，故 $\operatorname{rk}E=\operatorname{rk}F$。

对两个相等的类应用命题 3.8，再用命题 3.6 的直和公式及命题 3.5 的秩一情形，得到
$$
\langle\det E\rangle\langle L\rangle
=\langle\det F\rangle\langle N\rangle.
$$
由命题 3.7，乘上 $\langle(\det F)^\vee\rangle$ 可以消去右侧的 $\langle\det F\rangle$。由于这里比较的是线丛的同构类，结论是实际的线丛同构：
$$
N\cong \det E\otimes(\det F)^\vee\otimes L.
$$

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 的题解。** 由命题 3.2，$\operatorname{rk}\xi_n=1+(n-1)=n$。由命题 3.5 和 3.8，$\det([L])=\langle L\rangle$，而 $\det([\mathbf 1_X])$ 是张量积群的单位元。即使 $n-1$ 为负，平凡线的这项贡献仍然是单位元，所以 $\det(\xi_n)=\langle L\rangle$。

若 $n\ge 1$，取 $E=L\oplus\mathbf 1_X^{\oplus(n-1)}$ 即可，其中零份直和是零丛。若 $n<0$，实际向量丛的秩不可能为负，因而不存在这样的 $E$。若 $n=0$ 且 $\xi_0=[E]$，则 $E$ 必须秩为零；此时零截面给出 $0_X$ 到 $E$ 的丛同构。因此 $\xi_0=0$，它的行列式是单位元，迫使 $L\cong\mathbf 1_X$。反过来，若 $L\cong\mathbf 1_X$，则 $\xi_0=[L]-[\mathbf 1_X]=0=[0_X]$。所以 $n=0$ 时恰好在 $L$ 平凡的情况下可以实现。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 的题解。** 由局部平凡性和紧性，取有限开覆盖 $U_1,\ldots,U_m$，并在每个 $U_i$ 上选 $L$ 的标架 $u_i$。取题给的从属单位分解 $\rho_1,\ldots,\rho_m$。对 $v,w\in L_x$，在 $x\in U_i$ 时写 $v=v_i u_i(x)$、$w=w_i u_i(x)$，定义
$$
B_x(v,w)=\sum_{i:\,x\in U_i}\rho_i(x)\,v_iw_i.
$$
每项在 $U_i$ 上连续，在 $U_i$ 外按零处理。由于 $\rho_i$ 的支集包含在 $U_i$ 中，每个 $U_i$ 外的点都有一个邻域使这一项恒为零，故延拓后的项仍连续。于是 $B_x$ 是连续变化的双线性形式。若 $v\ne 0$，至少有一个 $\rho_i(x)>0$，而该标架中的 $v_i\ne 0$，所以 $B_x(v,v)>0$。

逐纤维将 $v\otimes w$ 送到 $(x,B_x(v,w))$，得到 $L\otimes L\to\mathbf 1_X$。在任一局部标架 $u$ 中，这个映射把 $u\otimes u$ 送到正的连续函数 $B_x(u(x),u(x))$，所以它连续可逆。这证明了 $L\otimes L\cong\mathbf 1_X$。

最后，命题 3.8 说明 $\det(\xi)$ 是某条实线丛的同构类，且 $\det(2\xi)=\det(\xi)^2$。刚才证明的张量平方公式给出 $\det(2\xi)=\langle\mathbf 1_X\rangle$。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 命题 4.2 给出 $E,F$ 的基点秩，并将非负整数 $r$ 送到 $[\varepsilon_X^{r}]$。代入命题 4.4 的公式，得到
$$
q_{x_0}([E])=[E]-[\varepsilon_X^{r_E}],
\qquad
q_{x_0}([F])=[F]-[\varepsilon_X^{r_F}].
$$
两者都在 $K^0(X)$ 的子群 $\widetilde K^0(X,x_0)$ 中，所以可以在 $K^0(X)$ 里判断它们是否相等。对这两个差元应用式 (4.1)，两边交叉加入平凡丛，正好得到题设的同构条件。差元判据是双向的，因此同一个 $H$ 若使该同构成立，也足以推出两个约化元相等。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 按例题 4.6，$\widetilde K^0(T,t_0)$ 的元素是满足 $v(t_0)=0$ 的函数 $v:T\to\mathbb Z$。回拉把 $d$ 处的纤维取成原丛在 $f(d)$ 处的纤维，故 $\widetilde K^0(f)(v)=v\circ f$。因为 $f(d_0)=t_0$，所得函数在 $d_0$ 处为零。

若 $f$ 满射，$v\circ f=0$ 就迫使 $v$ 在 $T$ 的每一点都取零值，所以同态是单射。若 $f$ 不满射，取未被取到的一点 $t$。由于 $t_0$ 已被取到，$t\ne t_0$。只在 $t$ 处取 $1$、别处取 $0$ 的函数是非零约化元，却被拉回为零。

若 $f$ 单射，给定 $D$ 上任意满足 $u(d_0)=0$ 的函数，可在 $f(D)$ 上规定 $v(f(d))=u(d)$，并在其余点规定 $v=0$。单射性保证取值没有冲突，且 $v(t_0)=0$，因此 $u$ 是回拉像。若 $f$ 不单射，取不同的 $d,d'$ 使 $f(d)=f(d')$，并可重命名使 $d\ne d_0$。任何回拉函数在这两点取值相同；只在 $d$ 处取 $1$、其余点取 $0$ 的约化元不满足这个条件，因而不在像中。这些论证也涵盖了其中一个空间只有一个点的情形。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** $A,B$ 是 $X$ 的闭子空间，因而都是紧 Hausdorff 空间。先考虑普通 $K$ 群上的限制。限制保持零丛和直和，由 4.1 节的差元构造得到同态
$$
K^0(X)\longrightarrow K^0(A)\oplus K^0(B).
$$
它是满射：给定两块上的差元 $[E_A]-[F_A]$、$[E_B]-[F_B]$，把 $E_A,E_B$ 的总空间取不交并，投影到 $X$，得到丛 $E$；同样用 $F_A,F_B$ 得到 $F$。由于两块都是开集，各块的局部平凡化仍是 $X$ 上的局部平凡化。于是 $[E]-[F]$ 限制为指定的两个差元。

它也是单射。若 $[E]-[F]$ 在两块限制后都为零，则由式 (4.1)，分别存在 $A$ 上的丛 $H_A$ 和 $B$ 上的丛 $H_B$，使限制后的 $E,F$ 加上相应的丛后同构。把 $H_A,H_B$ 拼为 $X$ 上的 $H$，把两块的同构及其逆分别拼接，便有 $E\oplus H\cong F\oplus H$。再用式 (4.1) 得到 $[E]-[F]=0$。

由于 $x_0\in A$，在这个同构下，$X$ 上的基点秩只等于第一项在 $x_0$ 处的秩。取核便得到所求同构。具体地，$B$ 上的差元 $[E_B]-[F_B]$ 可以把两个丛都在 $A$ 上补成零丛，再在 $X$ 上取差来表示。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 把 $q_a,q_b$ 的值都视为 $K^0(X)$ 中的元素。由命题 4.2 和命题 4.4，二者都将 $s_X(\mathbb Z)$ 送到零，并且各自在对应的约化群上是恒等映射。对 $\alpha\in\widetilde K^0(X,a)$，有
$$
q_a(q_b(\alpha))
=q_a\bigl(\alpha-s_X(\epsilon_b(\alpha))\bigr)
=q_a(\alpha)=\alpha.
$$
同样，对 $\beta\in\widetilde K^0(X,b)$，有 $q_b(q_a(\beta))=q_b(\beta)=\beta$。所以两个限制互为逆映射。

若没有开闭子集把 $a,b$ 分开，任取 $\gamma\in K^0(X)$。4.2 节说明它的虚秩函数局部常值，故取值等于 $\epsilon_a(\gamma)$ 的点构成开闭子集。这个子集含 $a$，于是也含 $b$。因此 $\epsilon_a(\gamma)=\epsilon_b(\gamma)$，两同态的核相等。

反过来，若有开闭子集把两点分开，必要时取补集，得到含 $b$ 而不含 $a$ 的开闭集 $U$。在 $U$ 上取平凡线丛，在补集上取零丛，得到 $X$ 上的丛 $E$。此时 $\epsilon_a([E])=0$ 而 $\epsilon_b([E])=1$，所以两个核不相等。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 两个线丛在基点的秩都是一，故由命题 4.2 和定义 4.3，$\alpha$ 是约化元。若 $L\cong M$，则两者的类相同，$\alpha=0$。

对正整数 $n$，若 $n\alpha=0$，由直和给出的加法和式 (4.1)，存在复向量丛 $H$，使
$$
L^{\oplus n}\oplus H\cong M^{\oplus n}\oplus H.
$$
第三章命题 3.5、3.6 在连通实空间上讨论行列式线丛。这里所需的复数、局部常秩版本可直接由同样的局部构造得到：把 $E_x$ 送到 $\bigwedge^{\dim_{\mathbb C}E_x}E_x$，在局部平凡化上用最高外幂标架；重叠处秩相同，转移函数为复转移矩阵的行列式，故这些局部图粘成复线丛 $\det E$。秩为零时取 $\bigwedge^0 E_x=\mathbb C$。丛同构逐纤维取最高外幂后仍是连续同构。按 $E$ 在前、$F$ 在后拼接标架，直和的转移矩阵为块对角形，行列式等于两块行列式的乘积；因此局部的外积同构粘成 $\det(E\oplus F)\cong\det E\otimes\det F$。线丛的行列式就是它本身。现在对上式取行列式，得到
$$
L^{\otimes n}\otimes\det H\cong M^{\otimes n}\otimes\det H.
$$
$\det H$ 是线丛，与其对偶线丛张量后由逐纤维求值得到平凡线丛。因此两边再张量 $(\det H)^\vee$，便有 $L^{\otimes n}\cong M^{\otimes n}$。取 $n=1$，也就证明了 $\alpha=0$ 蕴含 $L\cong M$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 按例题 5.4 的逐点分类，$K^0(D)=\mathbb Z^3$、$K^0(B)=\mathbb Z^2$。命题 5.2 的纤维公式给出
$$
f^*(m,n)=(n,m,n).
$$
以 $u$ 为靶空间的基点时，输入的约化类是 $(0,n)$，拉回得 $(n,0,n)$。依定义 5.6，以 $a$ 为源空间的基点要减去 $n(1,1,1)$，所以 $f^\natural_{a,u}(0,n)=(0,-n,0)$。以 $b$ 为源空间的基点不必减去任何项，故 $f^\natural_{b,u}(0,n)=(n,0,n)$。后者是直接限制，因为 $f(b)=u$；前者不是，例如取 $n=1$，未经校正的拉回在 $a$ 处的虚秩非零。

按命题 5.5，$T^D_{a,b}$ 要减掉输入在 $b$ 处的虚秩乘以 $u_D$，这里 $u_D=(1,1,1)$。所以
$$
T^D_{a,b}(0,-n,0)=(0,-n,0)-(-n)(1,1,1)=(n,0,n),
$$
正是 $f^\natural_{b,u}(0,n)$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** $A$ 与 $B$ 是 $X$ 中互不相交的开闭子集。$X$ 上的丛限制到它们，得到一对丛；反过来，这一对丛的总空间作不交并，投影到 $A\sqcup B$，各自的局部平凡化给出并上的局部平凡化。这两种操作在同构类上互逆，也保留零丛和直和。由 Grothendieck 群的普遍性质，它们诱导互逆的群同态。这里在群上把一对类拼起来，可以先分别用丛的差表示，再把正项与正项、负项与负项拼接；也可把两块上的丛分别用零丛延拓后相加。因此限制给出所需的直和识别，且 $u_X$ 对应 $(u_A,u_B)$。

把约化类看成各自原群里的元素。以 $a$ 为基点的坐标 $(\beta,\gamma,n)$ 对应
$$
(\beta,\gamma+nu_B)\in K^0(A)\oplus K^0(B),
$$
其中 $\beta$ 在 $a$ 处的虚秩为零，$\gamma$ 在 $b$ 处的虚秩为零。命题 5.3 的劈裂说明这个表示存在且唯一。以 $b$ 为基点时，坐标 $(\beta',\gamma',m)$ 则对应 $(\beta'+mu_A,\gamma')$。由于第一个类在 $b$ 处的虚秩为 $n$，命题 5.5 给出的换点结果为
$$
(\beta,\gamma+nu_B)-n(u_A,u_B)=(\beta-nu_A,\gamma).
$$
用以 $b$ 为基点的坐标表示，它是 $(\beta,\gamma,-n)$。两块内部的约化坐标未变，变化的是记录另一块虚秩的整数。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 在 $Y$ 的直和坐标下，$(\beta,n)$ 表示 $j_y(\beta)+nu_Y$。命题 5.2 给出 $f^*u_Y=u_X$，而 $p_x(u_X)=0$。取 $X$ 一侧的约化投影和基点虚秩，分别得到
$$
(\beta,n)\longmapsto
\bigl(f^\natural_{x,y}(\beta),\ n+r_{f(x)}(j_y(\beta))\bigr).
$$
若 $f$ 常值于 $b\in Y$，则 $f^*E$ 就是 $X\times E_b$：拉回总空间中每个第二坐标都在同一根纤维 $E_b$ 内。这是秩为 $\dim E_b$ 的平凡丛。对丛的差作减法，得到 $f^*\alpha=r_b(\alpha)u_X$，因此校正拉回为零，直和坐标公式为 $(\beta,n)\mapsto(0,n+r_b(j_y(\beta)))$。

设右侧竖直同态为 $h:\mathbb Z\to\mathbb Z$。若劈裂方块交换，则 $s_X\circ h=f^*\circ s_Y=s_X$。由于命题 5.3 中 $s_X$ 是单射，$h$ 必定是恒等。取秩方块于是要求 $r_x\circ f^*=r_y$，即 $r_{f(x)}=r_y$。反之，若此条件成立，$r_{f(x)}(j_y(\beta))=0$，上面的直和公式变成 $(\beta,n)\mapsto(f^\natural_{x,y}(\beta),n)$。取左侧同态为 $f^\natural_{x,y}$、右侧为恒等，三个方块都交换。特别地，当两个取秩同态不同时，只校正左侧同态不能补救。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** $s$ 在孤立点处连续；在 $0$ 处，任何含 $0$ 的邻域都包含一条尾部，而 $s$ 把足够靠后的尾部映入其中，所以也连续。用例题 5.8 的坐标省略恒为零的 $a_0$，由命题 5.2 的纤维公式，
$$
\widetilde s^*(a_1,a_2,a_3,\ldots)=(a_2,a_3,a_4,\ldots).
$$
核由形如 $(a_1,0,0,\ldots)$ 的列组成，同构于 $\mathbb Z$。像是整个有限支撑序列群，因为在任意有限支撑序列前补一个零就给出原像。

取 $t(0)=t(1)=0$，并令 $t(1/(n+1))=1/n$，其中 $n\ge1$。它连续，因为对任何含 $0$ 的邻域，足够靠后的尾部仍被送入该邻域，而其余点均孤立。它保基点，且 $t\circ s$ 在每一点都取原值。命题 5.3 的反向复合法则给出 $\widetilde s^*\circ\widetilde t^*=\operatorname{id}$，所以 $\widetilde s^*$ 是 $\widetilde t^*$ 的左逆。坐标上，$\widetilde t^*$ 正是先在序列前补零，再由 $\widetilde s^*$ 删掉这个零。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 记 $Q_x$ 为所有含 $x$ 的开闭子集之交。按题给的拓扑结论，$Q_x$ 等于 $x$ 的连通分支。由此可以把连通分支的区别转成一个具体线丛的秩差。

若 $x,y$ 同属一个分支，虚秩的局部常值性给出 $r_x=r_y$。若分属不同分支，则 $y\notin Q_x$，故存在含 $x$ 而不含 $y$ 的开闭集。在该开闭集上取平凡线丛，在其补集上取零丛，所得类满足在 $x$ 处的秩为 $1$、在 $y$ 处的秩为 $0$，所以两个取秩同态不同。把这一判别用于 $Y$ 中的 $f(x)$ 与 $y$，由命题 5.7 可知，普通拉回能直接限制到约化群，当且仅当 $f(x)$ 与 $y$ 位于 $Y$ 的同一个连通分支。

</div>

<div data-mb-solution="kt-relative-discrete-pair-answer" data-mb-for="kt-relative-discrete-pair">

**练习 5.6 解答。** $X/A$ 有基点 $[A]$ 和另一个点 $c$，故相对群是 $\mathbb Z$，坐标为 $c$ 处的约化秩。按 $a,b,c$ 的次序写绝对群坐标，得到
$$
\mathbb Z\xrightarrow{\ n\mapsto(0,0,n)\ }\mathbb Z^3
\xrightarrow{\ (x,y,z)\mapsto(x,y)\ }\mathbb Z^2 .
$$
第一个箭头的像等于第二个箭头的核。若 $A=\varnothing$，商为 $X_+$，新添的孤立点是基点，相对群为 $\mathbb Z^3$。若 $A=X$，整个空间缩成基点，约化群为零。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** $E(x,y)=(x+ay,0)$，再作用一次还是 $(x+ay,0)$，故 $E^2=E$。任何 $(x,0)$ 都在像中，所以 $\operatorname{im}E=R(1,0)$；而 $E(x,y)=0$ 等价于 $x=-ay$，故 $\ker E=R(-a,1)$。取以这两个向量为列的矩阵及其逆：
$$
U=\begin{pmatrix}1&-a\\0&1\end{pmatrix},
\qquad U^{-1}=\begin{pmatrix}1&a\\0&1\end{pmatrix}.
$$
第一列被 $E$ 保持，第二列被 $E$ 杀掉，故 $EU=U\operatorname{diag}(1,0)$，即所求。这里并未要求 $a$ 可逆。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 在例题 6.10 的坐标中，$[P]=(3,1)$，$[Q]=(1,2)$。因此
$$
[P]-[Q]=(2,-1),\qquad [P][Q]=(3,2).
$$
后者来自逐分量的张量积维数，也可直接观察 $e_1R\otimes_R e_2R=0$：对任意 $u\in e_1R,v\in e_2R$，$u\otimes v=e_1u\otimes v=u\otimes e_1v=0$。同一分量的秩一模自张量仍是该秩一模，由各分量上的域张量可见。自由秩一的类是 $(1,1)$，而 $(2,-1)$ 不在它的整数倍构成的对角线上。沿 $k\to k\times k$ 扩张标量时，$k^r$ 变成 $R^r$，故 $K_0(k)\to K_0(R)$ 为 $n\mapsto(n,n)$，也适用于负的群元素。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 对 $n$ 归纳，$n=0$ 时只有零模。设 $M\subset\mathbb Z^n$，把首坐标记为 $\pi$。若 $\pi(M)=0$，则直接将 $M$ 置于 $\mathbb Z^{n-1}$ 应用归纳。否则 $\pi(M)=d\mathbb Z$，取正的生成元 $d$ 及其提升 $m_0\in M$。若 $\pi(m)=ad$，则 $m-am_0\in\ker(\pi|_M)$；而 $\pi(am_0)=0$ 蕴含 $a=0$。因此
$$
M=\mathbb Zm_0\oplus\ker(\pi|_M).
$$
核在 $\mathbb Z^{n-1}$ 中，由归纳有限自由，故 $M$ 也是。有限投射模由命题 6.2 可视作某个这样的子模，因而有限自由。张量 $\mathbb Q$ 得到向量空间，其维数区分自由秩，所以 $V(\mathbb Z)$ 是 $\mathbb N$，$K_0(\mathbb Z)\cong\mathbb Z$，生成元为 $[\mathbb Z]$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 命题 6.5 给出 $[P]-[R^r]=0$ 当且仅当加同一个 $R^a$ 后 $P\oplus R^a\cong R^r\oplus R^a$。右侧正是 $R^{r+a}$，故第一结论成立。给该同构两侧同时加上 $Q$，左侧按 $P\oplus Q\cong R^n$ 等于 $R^{n+a}$，所以
$$
Q\oplus R^{r+a}\cong R^{n+a}.
$$
因此给 $Q$ 增加的自由秩可取 $r+a$，所得自由秩为 $n+a$。论证并没有声称 $P$ 或 $Q$ 不加任何补模便自由。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** $(x)$ 与 $(y)$ 都是素理想，因为商环分别是 $k[y]$、$k[x]$。每个素理想 $\mathfrak p$ 都含有 $(x)$ 或 $(y)$，因为 $xy=0$。若 $\mathfrak p$ 含 $(x)$，按命题 6.8 选 $D(s)$ 为含 $\mathfrak p$ 且 $r_P$ 恒定的基本开集。由 $s\notin\mathfrak p$ 可知 $s\notin(x)$，故 $(x)\in D(s)$，从而 $r_P(\mathfrak p)=r_P((x))$。含 $(y)$ 情形同理。在共同的点 $(x,y)$ 应用两种情况，得到 $r_P((x))=r_P((y))$，故全谱同秩。

这只使秩函数降低为一个整数，并未证明两个同秩模加自由模后一定同构。它给出 $K_0(R)\to\mathbb Z$，且因 $[R]$ 的秩为 $1$ 而满射；若要用此映射得到所求同构，还需要证明其核为零。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 末端取常数项的商映射 $R\to k$，核是 $(x,y)$，正是前一映射的像。若 $xa+yb=0$，模去 $x$ 后在整环 $k[y]$ 中有 $y\overline b=0$，故 $b=xu$。代回 $x(a+yu)=0$，在 $R$ 中消去 $x$ 得 $a=-yu$。这说明中间的核就是第一映射的像；反向包含也由 $x(-yu)+y(xu)=0$ 直接成立。第一映射是单射，因为 $xu=0$ 蕴含 $u=0$，末映射显然满射。由这个分解，
$$
\chi_R(k)=[R]_K-[R^2]_K+[R]_K=0.
$$
在 $G_0(R)$ 中逐次对其像与核使用短正合关系，得到 $[k]_G=c_R(\chi_R(k))=0$。论证只用了该模有有限自由分解，不需要证明 $c_R$ 对整个环是同构。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 从 $\mathbb Z^4$ 到 $M$ 的满射保留前两坐标，后两坐标分别模 $6,10$。核由 $(0,0,6,0),(0,0,0,10)$ 自由生成。这给出
$$
0\to\mathbb Z^2\xrightarrow{(a,b)\mapsto(0,0,6a,10b)}
\mathbb Z^4\to M\to0,\qquad
\chi_{\mathbb Z}(M)=2[\mathbb Z]_K .
$$
所求短正合列取
$$
0\to\mathbb Z/2\xrightarrow{\bar a\mapsto\overline{3a}}
\mathbb Z/6\xrightarrow{\bar b\mapsto\bar b\bmod3}
\mathbb Z/3\to0 .
$$
第一箭头把两个元素送到 $0,3$，恰给出第二箭头的核，而后一箭头满射。这证明 $[\mathbb Z/6]_G=[\mathbb Z/2]_G+[\mathbb Z/3]_G$。对每个 $m=2,3,6$，用 $0\to\mathbb Z\xrightarrow{m}\mathbb Z\to\mathbb Z/m\to0$ 得 $[\mathbb Z/m]_G=0$。三个模都非零，只是群关系将它们送到零类。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** $R$ 是有限维 $k$-代数，因而 Noether；常数项非零的元素用有限几何级数求逆，所以 $R$ 局部，极大理想为 $(t)$。有限投射模都是自由的，$K_0(R)$ 以 $[R]_K$ 为基。对有限生成模 $M$ 有有限链
$$
M\supseteq tM\supseteq\cdots\supseteq t^{m}M=0.
$$
每个商被 $t$ 杀掉，故其 $G_0$ 类是其 $k$-维数乘 $[k]_G$，且各维数之和为 $\dim_k M$。因此 $[M]_G=\dim_k(M)[k]_G$；维数本身可加且 $[k]_G$ 的维数是 $1$，所以 $G_0(R)\cong\mathbb Z$。因 $\dim_k R=m$，在两组基中 $c_R$ 是乘 $m$。而 $R/(t^a)$ 的 $k$-维数是 $a$；若有有限投射分解，其类必属于 $c_R$ 的像（对分解逐步用短正合关系），与 $1\le a<m$ 矛盾。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** $R$ 是整环，故
$$
0\to R\xrightarrow{t}R\to R/(t)\to0
$$
短正合。因此 $[R/(t)]_G=0$。但 $S\otimes_R M\cong M/tM$，正向映射 $\bar r\otimes m\mapsto rm+tM$，逆映射 $m+tM\mapsto 1\otimes m$。当 $M=R/(t)$ 时，这个张量模为 $S$，而 $[S]_G$ 在 $G_0(S)\cong\mathbb Z$ 中对应维数 $1$，不能是零元素的像。所以给定规则不能定义群同态。

不把增广项算入复形，把分解的两个自由项张量到 $S$ 后，在一次和零次得到二项复形 $S\xrightarrow{0}S$。一次同调是整个源 $S$，零次同调是整个靶 $S$。交错类为 $[S]_G-[S]_G=0$。错误的规则只计算到了零次同调 $S\otimes_R M$；另一个 $S$ 恰好是原来单射经过非平坦换环后新增的核。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 例题 7.2 给出 $[R]_G=2[k]_G=[k\oplus k]_G$。另一方面，从 $k\oplus k$ 开始，可以反复使用 $R^2$ 的自由满射：
$$
\cdots \xrightarrow{\ \varepsilon\ }R^2
 \xrightarrow{\ \varepsilon\ }R^2
 \longrightarrow k\oplus k\longrightarrow0 .
$$
最后一箭头模去 $\varepsilon$。在 $R$ 上乘 $\varepsilon$ 的核与像均是 $\varepsilon R$，因为 $\varepsilon(a+b\varepsilon)=a\varepsilon$。故以上各步的关系模都是 $(\varepsilon R)^2\cong k\oplus k$。它不是投射模：若为有限投射就必是有限自由模，但非零自由模不会被 $\varepsilon$ 整体杀掉。

现在假设另有长度 $d$ 的有限投射分解。记周期分解与有限分解的关系模为 $K_j,L_j$，其中 $K_0=L_0=k\oplus k$，$L_d$ 是有限分解最高次投射项。记两边从 $P_j,Q_j$ 到相应关系模的满射。归纳证明存在有限投射模 $U_j,V_j$，使 $K_j\oplus U_j\cong L_j\oplus V_j$。在 $j=0$ 取 $U_0=V_0=0$。若第 $j$ 步成立，给 $P_j\to K_j$ 与 $Q_j\to L_j$ 各加上 $U_j,V_j$ 的恒等映射，便得到两条靶可视为同一个模的投射满射，其核仍分别是 $K_{j+1},L_{j+1}$。Schanuel 引理给出
$$
K_{j+1}\oplus(Q_j\oplus V_j)\cong
L_{j+1}\oplus(P_j\oplus U_j).
$$
这就是下一步。到 $j=d$，右端 $L_d\oplus V_d$ 是投射模，故左端的直和因子 $K_d$ 也投射（复合包含、提升及投影即可验证）。这与每一步的 $K_d\cong k\oplus k$ 不投射矛盾，亦包含 $d=0$ 的情形。维数可加是必要条件，但等于某个投射模的维数，甚至在 $G_0$ 中等于它的类，都不够推出有限投射分解存在。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 直接相乘得 $a^2-a=\varepsilon^2 1$。因此
$$
e=a-(2a-1)\varepsilon^2 1
=\begin{pmatrix}1-\varepsilon^2&\varepsilon\\
\varepsilon&\varepsilon^2\end{pmatrix}.
$$
式 (8.1) 中误差的平方是 $\varepsilon^4 1=0$，故 $e^2=e$。设其第一列为 $u=(1-\varepsilon^2,\varepsilon)^{\mathsf T}$，第二列为 $\varepsilon u$，因为 $\varepsilon^3=0$。所以像模为 $Ru$。$u$ 的第一分量是单位；若 $r u=0$，第一分量便推出 $r=0$，故 $Ru$ 为秩一自由模。在特征 $2$ 中，$1-\varepsilon^2$ 写作 $1+\varepsilon^2$，仍是单位；上述修正公式、像模及秩的结论不变。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 中国剩余定理给出 $R/I\cong k\times k$，两个坐标分别为在 $0$ 与 $1$ 处的值。$R$ 是主理想整环，有限投射模都是有限自由模（第七章例题 7.8），故 $K_0(R)=\mathbb Z[R]_K$。约化将 $[R]_K$ 送到 $[k\times k]_K$，而第六章的直积坐标把后者写成 $(1,1)$。所以群同态是 $n\mapsto(n,n)$，单射但不满射，特别遗漏 $(1,0)$。

若某个 $R$ 上的幂等矩阵的像模 $P$ 在约化后同构于 $(k,0)$，则 $P$ 为自由模 $R^n$，因而其约化在两个坐标的秩都是 $n$，不可能是 $(1,0)$。增大幂等矩阵的尺寸也不能解除秩障碍。这个理想不是幂零的；例如 $t(t-1)$ 在整环中没有任何正幂为零。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 约化后 $e,f$ 的像相同，因此 $w$ 模 $I$ 等于 $\bar e^2+(1-\bar e)^2=1$。于是 $w-1$ 属于幂零矩阵理想 $M_n(I)$，有限几何和给出 $w$ 的逆。由幂等性，
$$
we=fe,\qquad fw=fe,
$$
因为 $(1-e)e=0$、$f(1-f)=0$，故 $wew^{-1}=f$。在具体例子中，
$$
w=\begin{pmatrix}1&-\varepsilon\\0&1\end{pmatrix},\qquad
w^{-1}=\begin{pmatrix}1&\varepsilon\\0&1\end{pmatrix}.
$$
乘开验证 $wew^{-1}$ 的第一行是 $(1,\varepsilon)$，第二行全零，确为给出的 $f$。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 理想 $(t)$ 幂零，约化环为 $k\times k$。在这个商上，可按两个坐标幂等元分解任何有限模，即得到两个有限维 $k$-向量空间，各自的维数 $(r,s)$ 唯一决定同构类。模 $(e_1R)^{\oplus r}\oplus(e_2R)^{\oplus s}$ 是有限投射，它约化后恰给出对应维数。由命题 8.2，这样的提升与任何有同样约化的有限投射模同构，并且不同的 $(r,s)$ 不会给同构模。

若原模自由，则两坐标秩相等；反过来若 $r=s$，用 $R=e_1R\oplus e_2R$ 可将它重组为 $R^{\oplus r}$。按两个坐标作张量时，交叉项为零：若 $x=e_1x,y=e_2y$，则 $x\otimes y=x\otimes(e_1 y)=0$。同一分量的两个自由秩相乘，故群化之后
$$
(r,s)(r',s')=(rr',ss'),\qquad 1=(1,1).
$$

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 商模上的自同构可以利用 $P$ 的投射性提升到 $P$ 的自同态，再由命题 8.2 知这个提升必可逆，故自同构群的约化映射满射。其核的成员恰有形式 $1_P+u$，其中 $u:P\to IP$ 是 $R$-线性映射；把 $u$ 作为 $P$ 的自同态时有 $u(IP)\subseteq I^2P=0$，所以 $1_P+u$ 是自同构，逆为 $1_P-u$。若 $u,v$ 都是这样的映射，则 $uv=0$，故
$$
(1_P+u)(1_P+v)=1_P+(u+v).
$$
于是核与 $\operatorname{Hom}_R(P,IP)$ 的加法群同构。

在双数环例子中，自同态由在 $1$ 上的值决定，核是乘 $1+\lambda\varepsilon$ 的映射，$\lambda\in k$。乘法合成送 $\lambda,\mu$ 到 $\lambda+\mu$，这与 $\operatorname{Hom}_R(R,(\varepsilon))\cong k\varepsilon$ 的加法一致。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** 由 $72=8\cdot9$ 且两因子互素，$R\cong\mathbb Z/8\times\mathbb Z/9$。第一局部分量按理想 $(2)$ 的幂过滤，有三层一维 $\mathbb Z/2$；第二按 $(3)$ 的幂过滤，有两层一维 $\mathbb Z/3$。所以 $c_R(r,s)=(3r,2s)$，余核 $\mathbb Z/3\oplus\mathbb Z/2$（也同构于 $\mathbb Z/6$）。

因 $12\mid72$，模 $\mathbb Z/12$ 可以沿商映射取作 $R$ 模。它在这两个局部坐标中分别是 $\mathbb Z/4$ 与 $\mathbb Z/3$：第一是 $\mathbb Z/8$ 的四元素商，第二是 $\mathbb Z/9$ 的三元素商。因而其 $G_0(R)$ 坐标为 $(2,1)$。第一坐标非 $3$ 的倍数，第二也非 $2$ 的倍数，所以这一类不在比较映射的像里。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** $R_1$ 的极大理想由 $u,v$ 的类张成，平方为零，作为实向量空间是二维。加上一维剩余域 $\mathbb R$，$R_1$ 的长度和实维数都是 $3$。$R_2$ 的极大理想 $t\mathbb C$ 与剩余域 $\mathbb C$ 各贡献一层，故长度为 $2$，但每层实维数 $2$，所以 $R_2$ 的实维数为 $4$。Cartan 映射按局部次序为 $(r,s)\mapsto(3r,2s)$，不应将第二个系数误写成 $4$。

$R_1/(u)\cong\mathbb R[v]/(v^2)$ 由两份剩余域组成，第一坐标是 $2$。第二项 $\mathbb C^{\oplus3}$ 是三份简单模，第二坐标是 $3$。因此所求类为 $(2,3)$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** $R$ 的两个局部分量长度为 $3,2$；$S\cong k[a]/(a^2)\times k$ 的两个局部分量长度为 $2,1$。以投射基和各自剩余域的简单模基排列，四个矩阵分别是
$$
K_0(q)=\begin{pmatrix}1&0\\0&1\end{pmatrix},
\quad q_*=\begin{pmatrix}1&0\\0&1\end{pmatrix},
\quad c_R=\begin{pmatrix}3&0\\0&2\end{pmatrix},
\quad c_S=\begin{pmatrix}2&0\\0&1\end{pmatrix}.
$$
第一个恒等矩阵的方向从 $R$ 到 $S$，第二个从 $S$ 到 $R$。相减可知式 (9.3) 的右端为 $(r,s)$。

直接看模也一样：$P$ 在 $R$ 两个局部分量分别是秩 $r,s$ 的自由模，因为有限投射模在局部环上自由（第六章引理 6.7）。乘 $I$ 后，分量是 $(a^2)^{\oplus r}$ 与 $(b)^{\oplus s}$（在此表示相应理想的直和）。理想 $(a^2)$ 和 $(b)$ 各是所在分量的一份剩余域，故长度坐标为 $(r,s)$。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** $S\cong k[v]/(v^2)$。在 $G_0(R)$ 中，短正合列给出 $[R]_G=[I]_G+[S]_G$。按待检验的赋值，左边送到 $[S]_G$；右边送到 $[I/I^2]_G+[S/IS]_G=[I]_G+[S]_G$，这次两类都在 $G_0(S)$ 中。原因是 $I^2=0$，且 $I$ 在 $S$ 上作用为零。$I$ 是一份简单模，在 $G_0(S)\cong\mathbb Z$ 中的类非零，所以此赋值不尊重关系，不能定义群同态；其数值矛盾是 $2=1+2$。

限制标量从 $S$ 的模到 $R$ 的模不改变底下的加法群、映射或正合性，只让 $R$ 通过 $S$ 作用。所以它确实诱导群同态，且把唯一的简单基类 $[k]_G$ 送到另一边的同名基类。故反方向的 $G_0(S)\to G_0(R)$ 是同构，与失败的逐模取商不矛盾。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** 若 $0\to P_d\to\cdots\to P_0\to M\to0$ 是有限投射分解，则在 $G_0(R)$ 中反复应用短正合列关系得
$$
[M]_G=\sum_{j=0}^d(-1)^j[P_j]_G.
$$
由式 (9.2)，每项 $[P_j]_G$ 的第 $i$ 个坐标是 $\lambda_i$ 的倍数，因此左边对应的 $\ell_{R_i}(e_iM)$ 也必然如此。

取 $M=\kappa_i$，它在第 $i$ 坐标取值 $1$。若这一简单模有有限投射分解，便有 $\lambda_i\mid1$，即 $\lambda_i=1$；反过来 $\lambda_i=1$ 意味着 $R_i$ 为域，故 $\kappa_i=R_i$ 作为 $R$ 模就是投射直和项 $e_iR$，有长度零的分解。所以每个简单模都有有限投射分解，当且仅当所有 $R_i$ 都是域。此时任意有限生成模都分解成各域上的有限维向量空间，可逐项写成若干份 $e_iR$，故本身就是有限投射。

</div>


## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解。** 首项 $3$ 不是单位，但第二行的首项 $2$ 是单位，逆元为 $5$。左乘有符号交换矩阵 $\begin{pmatrix}0&1\\-1&0\end{pmatrix}$，把 $g$ 化为
$$
\begin{pmatrix}2&2\\6&8\end{pmatrix}.
$$
再用第二行加 $6$ 倍第一行，因 $6+6\cdot2=0$、$8+6\cdot2=2$ 在模 $9$ 下成立，得到 $\begin{pmatrix}2&2\\0&2\end{pmatrix}$。第二列减第一列，便得到 $\operatorname{diag}(2,2)$。所有运算都是初等倍加或其乘积，所以 $K_1$ 类为 $[2][2]=[4]$，与行列式 $3\cdot2-1\cdot2=4$ 一致。模 $9$ 下 $4^2=7\ne1$、$4^3=1$，故阶为 $3$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解。** 令 $A=aE_{13}$、$B=E_{32}$，则 $A^2=B^2=BA=0$、$AB=aE_{12}$，且 $(AB)A=(AB)B=0$。因此
$$
\begin{aligned}
(I+A)(I+B)(I-A)(I-B)
&=(I+B+AB)(I-B)\\
&=I+AB=e_{12}(a).
\end{aligned}
$$
左侧正是 $\bigl[e_{13}(a),e_{32}(1)\bigr]$，其中三个指标都在三阶矩阵内。若起初给的是二阶 $e_{12}(a)$，将它添一个单位坐标，就是这里的三阶 $e_{12}(a)$。在稳定群中，扩大的矩阵与原矩阵代表同一元素；它已被写成交换子，所以在 Abel 化中为单位。这里无需也没有断言存在同样的二阶交换子表达式。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解。** 把证明中的块阶数取为一，有
$$
\operatorname{diag}(u,u^{-1})=
e_{12}(u)e_{21}(-u^{-1})e_{12}(u)\,
e_{12}(-1)e_{21}(1)e_{12}(-1).
$$
前三项之积为 $\begin{pmatrix}0&u\\-u^{-1}&0\end{pmatrix}$，后三项之积为 $\begin{pmatrix}0&-1\\1&0\end{pmatrix}$，按此顺序相乘得所求对角块。在交换域里，带负号的前一矩阵行列式为 $1$，而 $\begin{pmatrix}0&u\\u^{-1}&0\end{pmatrix}$ 的行列式为 $-1$。若特征不为 $2$，后者行列式不是 $1$，不可能是初等倍加的积；前者已经由前三个因子写成了这样的乘积。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解。** 在固定尺寸下，$R_1\times R_2$ 上的矩阵就是同尺寸的两份矩阵，乘积与求逆逐分量处理，故 $GL_n(R_1\times R_2)=GL_n(R_1)\times GL_n(R_2)$。稳定以后，任给两个不同尺寸的代表，都可分别添单位块到共同大小再配成一对；两个这样的代表若分量分别稳定相等，也可继续添到两种等式都成立的同一尺寸。因此在 $GL$ 上确实得到直积同构。

对初等群，从乘积环投影显然保留初等性；反过来，在某个分量的 $e_{ij}(a)$ 可由 $e_{ij}((a,0))$ 或 $e_{ij}((0,a))$ 提升，另一分量变为单位。逐项提升两个初等乘积再相乘，说明 $E$ 也恰是两初等群的直积。取商即得 $K_1$ 的同构。$\mathbb Z/4\mathbb Z$ 与 $\mathbb F_5$ 都是交换局部环，各自的 $K_1$ 由单位群给出；前者由 $3$ 生成、阶 $2$，后者由 $2$ 生成、阶 $4$。所求为 $C_2\times C_4$。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解。** 一个可逆整数矩阵的首列生成单位理想：用逆矩阵首行点乘该列即为 $1$。因此首列条目的最大公因数为 $1$。先用允许的有符号交换找一个非零条目放在首行。若当前首项为 $a\ne0$、另一个条目为 $b$，写 $b=qa+r$，$0\le r<|a|$，以该行减 $q$ 倍首行将它改成 $r$。若 $r=0$，这个条目已清除；若 $r\ne0$，用有符号交换把它放到首位，则新的主元绝对值严格减小。这个步骤对首列做有限次：有非零余数就减小主元，否则可直接清掉一个非首条目。所有操作保留首列生成的理想，所以当首列只剩一个非零条目时，它只能为 $\pm1$。

此时才用这个单位主元做列倍加，把首行的其他条目清掉。右下块仍是可逆整数矩阵，对它归纳即得对角阵，对角项全为 $\pm1$。由 (10.2)，其稳定类为对角项之积的类，且这个乘积就是行列式。因此每个类都由 $\pm1$ 的稳定类代表；取行列式时二者仍不同，故映射同构。带余除法只用于找整数倍数和整数余数，没有把只有 $\mathbb Q$ 中的消元矩阵拿来用。

</div>

<div data-mb-solution="kt-dvr-valuation-matrix-answer" data-mb-for="kt-dvr-valuation-matrix">

**练习 10.6 解答。** 因 $1+t$ 在 $R$ 中为单位，$\det g=t(1+t)$ 的 $t$ 进赋值为 $1$。所以 $\partial_1([g])=[k]$。一阶类 $[t^{-1}]$ 的边界为 $-[k]$，乘积的行列式为 $1+t$。矩阵 $\operatorname{diag}(1+t,1)$ 可逆于 $R$。它扩张到 $F$ 后有同一行列式，定理 10.3 在域 $F$ 上说明两个类相同。

</div>

<div data-mb-solution="kt-dvr-second-boundary-answer" data-mb-for="kt-dvr-second-boundary">

**练习 10.7 解答。** 行列式将 $K_1(R)\to K_1(F)$ 识别成 $R^\times\hookrightarrow F^\times$。由 (10.3) 在 $K_1(R)$ 处的正合性，$i_*$ 的像等于该单射的核，即零。再用同一列在 $K_1(k)$ 处的正合性得 $\operatorname{im}\partial_2=\ker i_*=K_1(k)=k^\times$。在 $K_2(F)$ 处正合给出 $\ker\partial_2=\operatorname{im}(K_2(R)\to K_2(F))$。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解。** $I_n+\varepsilon A$ 模 $\varepsilon$ 为 $I_n$，且逆为 $I_n-\varepsilon A$，所以给出相对核中的一个类。由 (11.4) 与定理 11.2，在 $1+(\varepsilon)$ 中对应
$$
\det(I_n+\varepsilon A)=1+\varepsilon\operatorname{tr}(A).
$$
因 $S[\varepsilon]/(\varepsilon^2)$ 作为 $S$-模为 $S\oplus\varepsilon S$，$\varepsilon s=0$ 对常数项 $s\in S$ 恰意味着 $s=0$。故所对应单位为 $1$ 当且仅当 $\operatorname{tr}A=0$。而相对核上的行列式是单射，类为单位与属于稳定 $E(R)$ 又是同一个判断。结论不需要 $S$ 是域或局部环。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解。** $R$ 是交换局部环：常数项非零的元素可逆，常数项为零的元素幂零。所以 $K_1(R)\cong R^\times=1+(\varepsilon)$，共有四个元素。$R/J=\mathbb F_2$，其单位群为平凡群，因此 $K_1(R/J)=1$，约化核就是全部 $K_1(R)$。$(1+\varepsilon)^2=1+\varepsilon^2\ne1$，再平方回到 $1$，故核由 $1+\varepsilon$ 生成，类型是 $C_4$。

单位滤过的非零相邻商为
$$
(1+J)/(1+J^2)\cong J/J^2\cong C_2,\qquad
(1+J^2)/(1+J^3)\cong J^2\cong C_2 .
$$
两组商的直积是每个元素的平方都为单位的 $C_2\times C_2$，而原群有四阶元素。故知道相邻两层不能断言原来的群就是它们的直积。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解。** 在特征 $p$ 的交换环中 $(1+t)^p=1+t^p$，因为其他二项式系数被 $p$ 整除。迭代得到 $(1+t)^{p^j}=1+t^{p^j}$。在 $R$ 中，$t^k$ 恰在 $k\ge m$ 时为零。令 $r$ 是满足 $p^r\ge m$ 的最小整数，则 $1+t$ 的阶整除 $p^r$，却不整除 $p^{r-1}$，故其阶恰为 $p^r$。

由定理 11.2，约化核为 $1+(t)$。每个单位可且仅可写成
$$
1+a_1t+\cdots+a_{m-1}t^{m-1}\quad (a_i\in\mathbb F_p),
$$
所以核的大小为 $p^{m-1}$。单个单位 $1+t$ 的阶未必等于整个核的大小；两者分别是在数生成的循环子群和所有常数项为 $1$ 的单位。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解。** 常数嵌入 $S\to S[\varepsilon]/(\varepsilon^2)$ 与约化复合为恒等，故在 $K_1$ 上给一个截面。$K_1$ 为交换群，所以每个类可唯一分解为一个截面像与一个约化核元素的乘积：先约化，再乘上相应截面像的逆；两部分交只有单位，因为截面像约化后保留原类。由定理 11.2 及 (11.3)，这个核等同于 $1+\varepsilon S\cong(S,+)$，所以有所说的直积，丝毫不需要 $S$ 局部。

在三阶截断中，两单位相乘为
$$
1+(a+c)\varepsilon+(b+d+ac)\varepsilon^2.
$$
其对数为 $(a+c)\varepsilon+\bigl(b+d+ac-(a+c)^2/2\bigr)\varepsilon^2$，而二次系数等于 $(b-a^2/2)+(d-c^2/2)$。因此它恰为两单位对数的和，交叉项 $ac$ 在二次修正中抵消。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解。** 整数可逆矩阵的行列式必为 $1$ 或 $-1$，故模 $5$ 后只可能为 $1$ 或 $4$；而 $\operatorname{diag}(2,1,\ldots,1)$ 可逆、行列式为 $2$，所以在稳定群上也没有提升。这就证明 $GL$ 约化不满。对 $K_1$ 同样取行列式判断：$K_1(\mathbb F_5)$ 的 $[2]$ 类不可能来自行列式为 $1$ 或 $-1$ 的整数矩阵，故 $K_1$ 约化不满。

这里的理想 $5\mathbb Z$ 不是幂零的；例如 $1+5=6$ 模 $5$ 是单位，但在 $\mathbb Z$ 中不是单位，不能用有限几何和给出逆。这正是命题 11.1 中“随便提升两个互逆矩阵，再将误差取逆”不能执行的地方。另一方面，对任一初等矩阵 $e_{ij}(\bar a)$，任选一个整数代表 $a$，$e_{ij}(a)$ 就是可逆且为初等的提升。目标中缺失的是行列式等于 $2$ 的类，而初等矩阵全处于行列式为 $1$ 的部分，这两点不矛盾。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解答。** 写 $c=\cos\theta,\ s=\sin\theta$，则
$$
P-Q_\theta=\begin{pmatrix}s^2&-cs\\-cs&-s^2\end{pmatrix},\qquad
(P-Q_\theta)^2=s^2 I .
$$
此矩阵自伴，故其算子范数为 $|s|$。横轴单位向量 $(1,0)$ 被 $Q_\theta$ 送到 $c(c,s)$，所以限制恰在 $c=0$ 时不是同构。此刻 $|s|=1$，所以把 $\|P-Q\|<1$ 换成 $\|P-Q\|\le1$ 会错误地包含两条正交直线的例子。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解答。** 有 $p\circ i=\mathrm{id}_{S^1}$，而 $i\circ p:(z,w)\mapsto(z,0)$ 与恒等映射由 $(z,w)\mapsto(z,tw)$ 同伦。定理 12.2 给 $p^*i^*E\cong E$；另一方向，对任一 $S^1$ 上的丛 $B$ 有 $i^*p^*B\cong B$。所以两拉回在丛同构类上互逆，且保直和，延伸后也在实 K 群上互逆。取相应基点 $1$ 和 $(1,0)$，这两个同态保虚秩，遂给约化群间的同构
$$
\{0,\mu\}\xrightarrow{\ p^*\ }\{0,p^*\mu\}.
$$
其逆为 $i^*$，并由 $i^*p^*\mu=\mu\ne0$ 知 $p^*\mu$ 确为非零的二阶元。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解答。** 若 $g$ 延拓成 $G$ 在 $D_+$ 上的矩阵函数，取 $A_+=G^{-1},\,A_-=I$。赤道上 $A_+g=I A_-$，由 (12.2) 得 $E_g\cong E_I$，而恒等拼接给平凡丛。

反之，若 $E_g$ 平凡，则命题 12.3 给 $A_+,A_-$ 使赤道上 $A_+g=A_-$。将 $D_-$ 与 $D_+$ 用保持赤道逐点不变的半球反射识别，可以把两者看成同一个圆盘上的矩阵函数。其乘积 $A_+^{-1}A_-$ 在整个圆盘上连续可逆，并在边界等于 $g$。这个论证不要求实可逆群道路连通。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解答。** $\det G=-2$，$\det H=-4$，同为负。因此按第十二章的端点拼接分类，两者同构，且各自同构于 $M\oplus\varepsilon^2$。它们的直和由块对角矩阵拼接，行列式是 $(-2)(-4)=8>0$，所以该秩六丛平凡。各自相对平凡秩三丛的虚差都为 $[M]+2[\varepsilon^1]-3[\varepsilon^1]=\mu$，它非零，但两份相加为零。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解答。** 把 $M$ 写成 $\mathbb R\times\mathbb R$ 的商，其中 $(s,v)\sim(s+1,-v)$，底空间坐标为 $e^{2\pi i s}$。拉回的底圆周用 $t\in[0,1]$ 表示，映像的连续抬升可取 $s=dt$。沿 $t$ 此段的固定实纤维坐标在首尾识别时，从 $s=0$ 到 $s=d$ 经过 $d$ 次符号变换，总矩阵为 $(-1)^d$。负整数时逆变换仍是乘 $-1$，故同一公式成立；$d=0$ 时确实只有同一固定纤维。于是 $p_d^*M$ 在奇 $d$ 时为 $M$，在偶 $d$ 时平凡。由于平凡线丛的拉回仍平凡，$p_d^*\mu=(d\bmod2)\mu$。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解答。** 三个线丛分别是 $L_3,L_{-5},L_2$，其绕数都非零，所以各自不平凡。它们的直和绕数 $3-5+2=0$，秩为 $3$，故由第十三章的分类同构于 $\varepsilon^3$。最后一项改为 $z^4$ 后，绕数是 $3-5+4=2$，故新丛同构于 $L_2\oplus\varepsilon^2$，并不平凡。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解答。** 令 $g_t(z)=\begin{pmatrix}z^2&1-t\\0&z^{-1}\end{pmatrix}$，则各时刻的行列式都为 $z\ne0$。终点是块对角拼接，给 $L_2\oplus L_{-1}$。所以秩为 $2$、绕数为 $1$，其标准形式为 $L_1\oplus\varepsilon^1$，其类为 $2[\varepsilon^1]+\beta$。添平凡丛只改变秩，不改变行列式绕数，因此不能变成平凡丛。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解答。** 分配张量积，实际丛有分解
$$
E\otimes F\cong L_{-1}\oplus L_2\oplus L_{-3}^{\oplus 2}\oplus\varepsilon^2 .
$$
各因子都是线丛或平凡线的和，所以秩为 $1+1+2+2=6$，绕数为 $-1+2-6=-5$。另一方面，$[E]=3+2\beta$，$[F]=2-3\beta$，用 $\beta^2=0$ 相乘得 $[E\otimes F]=6-5\beta$，两算法一致。按实际丛分类，标准形式为 $L_{-5}\oplus\varepsilon^5$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解答。** 把 $L_n$ 拉回时，两个半球仍有对应的原标架；赤道的拼接因子由 $z^n$ 变成 $(z^d)^n=z^{dn}$。所以 $s_d^*L_n\cong L_{dn}$，并有 $s_d^*(3[L_{-2}]-2[\varepsilon^1])=3[L_{-2d}]-2[\varepsilon^1]=1-6d\,\beta$。若 $d=0$，拼接因子恒等，拉回的线丛变平凡，虚类只剩秩一部分。这里整张悬挂映射并非常值：它还沿南北方向经过一条经线；去掉的是绕数，不是把底空间上的全部点缩成一个点。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解答。** $g^*=-g$，且对任一点，
$$
g^2=-(x^2+y^2+z^2)I=-I,\qquad \operatorname{tr}g=0,\qquad \det g=1 .
$$
所以 $g^*g=I$，确为 $SU(2)$ 值映射。置
$$
G_t=\cos(\pi t/2)\,g+\sin(\pi t/2)\,I .
$$
记 $c=\cos(\pi t/2),s=\sin(\pi t/2)$，则 $G_t^*G_t=(-cg+sI)(cg+sI)=(c^2+s^2)I=I$，并有 $\det G_t=s^2+sc\operatorname{tr}g+c^2\det g=1$。故同伦全程仍在 $SU(2)$ 中，端点依次为 $g,I$。这直接将对应拼接丛化为平凡丛。

</div>


## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

线丛的赤道拼接映射取值在 $\mathbb C^\times$，极分解后取值在 $S^1$。因为源 $S^3$ 单连通，映射提升到 $\mathbb R\to S^1$ 的覆盖空间；在那里可沿直线把抬升收缩为常值，所以拼接为零伦，线丛平凡。秩二时 (14.2) 给一个将 $S^3$ 参数化到 $SU(2)$ 的映射，它的度数为一，即使加入 $S^1$ 的行列式方向也不会抹去 $\pi_3(SU(2))$ 的这个整数（定理 14.1）。因此相应秩二丛不平凡。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

$g\,g^{-1}$ 是常值恒等。在 $\pi_3(U(2))$ 中，逐点乘积是加法，所以 $\nu(g^{-1})=-\nu(g)=-1$。也可将 $SU(2)$ 识别为单位四元数。取逆在单位球面上就是四元数共轭 $(a,b,c,d)\mapsto(a,-b,-c,-d)$；它来自 $\mathbb R^4$ 行列式为 $-1$ 的线性正交变换，因而在边界定向的 $S^3$ 上度数为 $-1$。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

记
$$
R_t=\begin{pmatrix}\cos t\,I&-\sin t\,I\\\sin t\,I&\cos t\,I\end{pmatrix},
\qquad
G_t=\operatorname{diag}(g,I)\,R_t\,\operatorname{diag}(I,g^{-1})\,R_t^{-1}
\quad (0\le t\le\pi/2).
$$
所有因子均酉并连续依赖于参数。$t=0$ 时中间的两个旋转为恒等，得到 $\operatorname{diag}(g,g^{-1})$。$t=\pi/2$ 时，$R_t$ 交换两个块（附上非影响共轭的符号），于是中间的块对角共轭成 $\operatorname{diag}(g^{-1},I)$，左乘 $\operatorname{diag}(g,I)$ 后就是恒等。故同伦不需要离开可逆矩阵空间。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

取 (14.2) 的三球面生成元 $g$，并令拼接映射在每点取 $g(z)^m$（$m<0$ 用可逆矩阵的负幂，$m=0$ 为恒等）。逐点乘法在同伦群上是相加，所以其整数为 $m$。添一个平凡方向把拼接映射改成 $\operatorname{diag}(g^m,1)$，而 $U(r)\to U(r+1)$ 在 $r\ge2$ 时诱导稳定同构，按生成元约定保留整数。重复此操作都不能改变整数。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

直和秩四，整数 $2+(-2)=0$，由定理 14.1 的固定秩分类判定它平凡。单独添平凡丛时只加秩、整数加零，所以整数仍为 $2$ 或 $-2$，都不能成为平凡丛。前一操作真正加了一个有相反整数的非平凡丛，后一操作没有，故两结果不矛盾。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

用 $u\mathrm j=\mathrm j\bar u$ 与 $\mathrm j v\mathrm j=-\bar v$，有
$$
(u+\mathrm j v)(a+\mathrm j b)=(ua-\bar v b)+\mathrm j(va+\bar u b).
$$
因此矩阵是 $\begin{pmatrix}u&-\bar v\\v&\bar u\end{pmatrix}$。两列的 Hermite 内积为零，列长平方同为 $|u|^2+|v|^2=1$，行列式也等于该值，故在 $SU(2)$ 内。例如 $u=0,v=1$ 给出非对角矩阵。这族完整覆盖 $SU(2)\cong S^3$，虽然行列式恒为一，却并非仅在一个圆周的标量方向上转动。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

取 $J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$。若 $G=\begin{pmatrix}u&-\bar v\\v&\bar u\end{pmatrix}$，直接相乘给
$$
JGJ^{-1}=\begin{pmatrix}\bar u&-v\\\bar v&u\end{pmatrix}=\bar G.
$$
故对两侧纤维同时用常值换基 $J$，就把 $H$ 的拼接变成复共轭丛的拼接。它们实际同构，故 $\nu(\bar H)=1$，而非 $-1$。行列式绕数的低维符号规律不能直接移到这一维。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

$H$ 的复秩是二，整数是一。由 (15.1)，$H\otimes H$ 复秩四，整数 $2\cdot1+2\cdot1=4$，其类是 $4+4\alpha$，不平凡。另一方面 $[H]=2+\alpha$，所以 $[H]^2=4+4\alpha+\alpha^2=4+4\alpha$。平方为零的是先减掉平凡秩二后的约化类 $\alpha$，而非实际丛 $H$ 的类，没有矛盾。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

单位四元数取逆是边界球面上由四元数共轭诱导的度数 $-1$ 的映射（第 14.2 题）。悬挂同样为次数 $-1$，所以推论 15.3 给 $f^*\alpha=-\alpha$，并且 $f^*H$ 的秩保持二、整数为 $-1$。$H\oplus f^*H$ 因而是秩四、整数零的丛，由实际固定秩分类而不仅是稳定等价可知它平凡。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

张量后秩为 $rs$，由 (15.1) 整数为 $sa+rb$。因 $rs\ge2$，固定秩分类给充要条件 $sa+rb=0$。取两个秩二的丛，整数分别为 $1,-1$（例如 $H$ 与用它的拼接矩阵逐点取逆得到的丛）。它们都非平凡；张量后的整数 $2-2=0$，故秩四张量积是平凡丛。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解答。** 一般整数 K 类唯一写成 $r+s x+t x^2$，其特征标为 $r+s h+(t-s/2)h^2$。所以充要条件是 $u\in\mathbb Z$、$a\in\mathbb Z$、$b+a/2\in\mathbb Z$。对 $1+h$ 最后一项为 $1/2$，不在像中；$2-3h+\tfrac32h^2$ 的最后一项为零，所以在像中，原像是 $2-3x$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解答。** 因 $x^3=0$，有
$$
(1-x)^m=1-mx+\frac{m(m-1)}2x^2 .
$$
对非负 $m$ 由有限二项式展开得出；对负整数也成立，因为该右端与对应 $-m$ 的右端相乘模 $x^3$ 等于一。特别 $[\gamma^{\otimes2}]=1-2x+x^2$，$[(\gamma^\vee)^{\otimes2}]=1+2x+3x^2$，相加减 $2$ 得 $4x^2$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解答。** $c_1(f^*\gamma)=-d h=c_1(\gamma^{\otimes d})$，所以由复线丛分类，$f^*x=1-(1-x)^d$。若 $d<0$，幂的意义是取对偶后的正幂，也可用整数截断环中单位 $1-x$ 的负幂计算。展开后最低一次项是 $d x$，所以对 $n\ge1$，在取 $n$ 次幂时任何高于一次的选择都使总次数超出 $n$，从而 $f^*(x^n)=d^n x^n$。若 $n=0$，唯一基类是秩类 $1$，拉回为恒等。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解答。** 在 $\ell$ 处，从 $\operatorname{Hom}(\ell,\mathbb C^{n+1})$ 到 $\operatorname{Hom}(\ell,\mathbb C^{n+1}/\ell)$ 的核为 $\operatorname{Hom}(\ell,\ell)$，由恒等映射给出这部分的全局平凡标架。因此有短正合列 $0\to\underline{\mathbb C}\to(\gamma^\vee)^{\oplus(n+1)}\to T\mathbf{CP}^n\to0$，K 类为 $(n+1)[\gamma^\vee]-1$。在 $n=2$，$[\gamma^\vee]=1+x+x^2$，切丛类为 $2+3x+3x^2$；其特征标是 $3e^h-1=2+3h+\tfrac32 h^2$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解答。** 限制把 $x$ 送到同名的类，故 $1,x,\ldots,x^m$ 已经提升目标的整个整数基，限制满射。核由 $x^{m+1},\ldots,x^n$ 自由张成，正是理想 $(x^{m+1})$。由长正合列，前一项 $K^1(\mathbf{CP}^m)=0$，故相对零次映入绝对零次并同构到该核，描述了一个秩为 $n-m$ 的整数自由群。限制满射且 $K^1(\mathbf{CP}^n)=0$，所以相对一次也是零。

</div>

<div data-mb-solution="kt-disk-pair-connecting-map-answer" data-mb-for="kt-disk-pair-connecting-map">

**练习 16.6 解答。** 商 $D^2/S^1$ 是 $S^2$，所以 $K^0(D^2,S^1)=\mathbb Z\beta$，$K^1(D^2,S^1)=0$。绝对零次 $K^0(D^2)=\mathbb Z$ 由秩给出，限制到 $S^1$ 上的 $K^0(S^1)=\mathbb Z$ 是恒等，于是 $q^*:K^0(D^2,S^1)\to K^0(D^2)$ 为零。

圆盘可缩，所以 $K^1(D^2)=K^1(\mathrm{pt})=0$，而 $K^1(S^1)\cong\widetilde K^0(S^2)\cong\mathbb Z$。连接的核是 $K^1(D^2)$ 的像，故为零。连接的像是相对零次到绝对零次箭头的核，故是整个相对零次群。因此连接是同构。用带基点的锥模型 $D^2\cup_{S^1} CS^1$ 时，先经塌缩 $CS^1$ 的等价识别该空间与 $D^2/S^1$，再塌缩圆盘本身得 $\Sigma S^1$，此复合的拉回给出连接。绝对 $K^1(S^1)$ 与其约化群一致，所以这一带基点计算适用于上式。

</div>

<div data-mb-solution="kt-degree-zero-cofiber-answer" data-mb-for="kt-degree-zero-cofiber">

**练习 16.7 解答。** 将二圆盘的整个边界粘到圆周的一个点，就得到 $S^1\vee S^2$。设 $i$ 是一骨架的包含，$c$ 塌缩一骨架。常值映射 $f_0$ 在约化群上诱导零同态，且 $\widetilde K^0(S^1)=0$。正合列的片段因此为
$$
0\longrightarrow\widetilde K^1(S^1\vee S^2)
\xrightarrow{i^*}\mathbb Z\xrightarrow{0}\mathbb Z
\xrightarrow{c^*}\widetilde K^0(S^1\vee S^2)\longrightarrow0 .
$$
两种约化群均为 $\mathbb Z$，奇次由 $i^*$ 识别为圆周的奇次群，偶次由 $c^*$ 从二球面的生成元送入。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 解答。** 在 $x^3=0$ 中有 $(1-x)^{-2}=1+2x+3x^2$，故 $e_K=-2x-3x^2$。乘单位 $(1-x)^2=1-2x+x^2$ 后得 $-2x+x^2=(1-x)^2-1$，两者的乘法核相同。后者乘 $a+b x+c x^2$ 时，一次系数为 $-2a$，二次系数为 $a-2b$；在整数系数下同时为零恰当 $a=b=0$，故核为 $\mathbb Z x^2$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 解答。** 在 $x^2=0$ 中，$(1-x)^m-1=-m x$，所以 $K^0(Y_{1,m})=\mathbb Z[x]/(x^2,mx)$，其约化零次是由 $x$ 的拉回生成的 $\mathbb Z/m\mathbb Z$。用绝对基底 K 环算乘法核：$-m x$ 乘 $a+b x$ 后为 $-ma x$，因为 $m\ge1$，只有 $a=0$ 才为零。因此 $K^1(Y_{1,m})\simeq\mathbb Z$，连接映射将一个生成元送到基底 K 环中的 $x$（选定该符号）。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 解答。** 约化零次基为 $x,x^2$，两条关系取 $-4x+6x^2$ 和 $4x^2$，整数关系矩阵可写成
$$
\begin{pmatrix}-4&0\\6&4\end{pmatrix}.
$$
行列式的绝对值为 $16$，各项最大公因数为 $2$。两个 Smith 不变因子是 $2,8$，故约化零次是 $\mathbb Z/2\oplus\mathbb Z/8$。仅看阶不能区分它与 $\mathbb Z/16$ 或 $\mathbb Z/4\oplus\mathbb Z/4$，这就是还要算各项最大公因数的理由。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 解答。** $m=1$ 时群作用平凡，$Y_{n,1}=S^{2n+1}$。关系 $(1-x)^1-1=-x$ 把所有正幂都杀掉，留下 $K^0=\mathbb Z$，故约化零次为零，无挠元可言。基底环中乘 $-x$ 的核为 $\mathbb Z x^n$，所以 $K^1=\mathbb Z$；在 $n=0$ 时这同样按 $x^0=1$ 解释。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 解答。** $e_K(L^\vee)=1-[L]=-[L](1-[L^\vee])$，而 $-[L]$ 是单位，其逆为 $-[L^\vee]$。因此换成对偶后，欧拉元生成同一个理想、乘法核也完全相同，(17.3) 的环和一次群不变。取度量在线性变量上按第二项为复线性：单位向量 $v$ 送到协向量 $\langle v,-\rangle$，其对偶范数为一。这个连续映射在每根纤维上是反线性等距同构，有连续的逆，因而给两个圆周丛的同胚（不必保持每个纤维的方向）。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**练习 18.1 解答。** 在三次以下，逆级数为 $1-a_1t+(a_1^2-a_2)t^2+\cdots$，而 $t\lambda_t'=a_1t+2a_2t^2+3a_3t^3+\cdots$。相乘并按 (18.2) 的符号读出
$$
\psi^1(y)=a_1,\qquad
\psi^2(y)=a_1^2-2a_2,\qquad
\psi^3(y)=a_1^3-3a_1a_2+3a_3 .
$$
当 $y=[L]$ 是线丛类时，$a_1=[L]$ 且 $a_2=a_3=0$，恰分别为 $[L],[L]^2,[L]^3$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**练习 18.2 解答。** 虚差的外幂级数是
$$
\lambda_t(y)=\frac{1+[L]t}{1+t}=1+\frac{yt}{1+t}
  =1+\sum_{i\ge1}(-1)^{i-1}y\,t^i .
$$
因此只要 $y\ne0$，后面的各项就不因 $L$ 的秩为一而消失；分母来自减去的平凡线，不能只看分子。在 $\mathbf{CP}^1$ 中 $y=-x$，有 $y^2=0$，于是 $\psi^m(y)=[L]^m-1=(1+y)^m-1=my$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**练习 18.3 解答。** 模 $x^3$，有 $\psi^2(x)=2x-x^2$，$\psi^3(x)=3x-3x^2$，平方的像分别为 $4x^2,9x^2$。所以对应矩阵相乘为
$$
\begin{pmatrix}2&0\\-1&4\end{pmatrix}
\begin{pmatrix}3&0\\-3&9\end{pmatrix}
 =\begin{pmatrix}6&0\\-15&36\end{pmatrix}.
$$
直接代入 $m=6$ 也有 $1-(1-x)^6=6x-15x^2\pmod{x^3}$，且该式平方只余 $36x^2$。故两种计算给出的两列逐项相同。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**练习 18.4 解答。** 第十七章将该空间的环写成 $\mathbb Z[x]/(x^2,6x)$，其中 $x=1-[\pi^*\gamma]$ 且 $\pi:Y_{1,6}\to\mathbf{CP}^1$ 是圆周丛投影。其约化部分是阶六的循环群，$\psi^2(x)=2x-x^2=2x$。被杀掉的是 $0,3x$，所以核由 $3x$ 生成，阶二；像由 $2x$ 生成，阶三。整个 $K^0$ 还含秩的一个 $\mathbb Z$，因为 $\psi^2(1)=1$，它完全落在整个环的加法像内，故全像并不只有三项。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**练习 18.5 解答。** 取一个拉回使 $y$ 的两个实际丛代表同时分裂。在其 K 环模 $q$ 后，$q$ 次幂是可加的（中间二项式系数均被 $q$ 整除），并保乘；故分裂后的线丛和差的 $q$ 次幂，等于对每条线取 $q$ 次幂再加减，也就是 $\psi^q$ 的像。由推论 18.2，拉回模 $q$ 有左逆，从而将这个等式读回。只有整数单射通常不够：如 $\mathbb Z\xrightarrow{\cdot q}\mathbb Z$ 单射，模 $q$ 后却是零映射。这里真正额外用到的是拉回有加法左逆。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1 解答。** 第二、第三幂和分别是 $c_1^2-2c_2$ 和 $c_1^3-3c_1c_2+3c_3$。除以 $2!$ 和 $3!$，得到 $\operatorname{ch}_2(E)=(c_1^2-2c_2)/2$，$\operatorname{ch}_3(E)=(c_1^3-3c_1c_2+3c_3)/6$。对给定两条线，形式根为 $a,-a$，所以 $e^a+e^{-a}$ 展开到普通次数六为 $2+a^2$；普通二次和六次的分量一正一负抵消。也可用 $c_1=0,c_2=-a^2,c_3=0$ 直接得到该式。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2 解答。** 由 $u^4=0$ 及乘法性，
$$
\operatorname{ch}(x)=u-\tfrac12u^2+\tfrac16u^3,\qquad
\operatorname{ch}(x^2)=u^2-u^3,\qquad
\operatorname{ch}(x^3)=u^3 .
$$
因此先补 $\tfrac12 x^2$ 去掉二次误差，再补 $\tfrac13 x^3$ 去掉剩下的三次误差。唯一的原像为 $w=x+\tfrac12x^2+\tfrac13x^3$，唯一性由 (19.1) 给出。这一类只有普通二次的非零分量，故 $\psi^m(w)=mw$。该坐标正是将 $-\log(1-x)$ 截至 $x^3$ 的多项式。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3 解答。** 因 $H^{2j}(S^{2r};\mathbb Z)=0$ 对 $0<j<r$ 成立，故前 $r-1$ 个正次 Chern 类都为零。Newton 恒等式给第 $r$ 幂和为 $(-1)^{r-1}r c_r$，即 $\operatorname{ch}_r(E)=(-1)^{r-1}c_r(E)/(r-1)!$。在球面上，Bott 外积生成约化 K 群的整格，且由 (19.2) 其特征标就是整数上同调的生成元，不只是某个有理非零倍数。故 $\operatorname{ch}_r(E)$ 是该生成元的整数倍，得到整除性。反过来取任意整数倍的 Bott 类，令其特征标为预期的带符号整数倍。它原可写为 $[E]-[F]$；给 $F$ 加一个补丛 $F'$ 使 $F\oplus F'$ 平凡，就把它写成 $[E\oplus F']-[\underline{\mathbb C}^N]$。于是实际丛 $E\oplus F'$ 的顶次特征标等于该整数倍，按前式实现想要的 $c_r$。这里只声称某个足够大的秩可行。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4 解答。** 对 $a x+b x^2$，等式 $\psi^2(a x+b x^2)=2(a x+b x^2)$ 的唯一约束是 $-a+4b=2b$，即 $a=2b$；因此特征值二的整子群是 $\mathbb Z(2x+x^2)$。特征值四的条件从 $x$ 的系数给 $2a=4a$，所以是 $\mathbb Z x^2$。这两子群之和恰由 $x$ 系数为偶数的类组成（$x^2$ 系数可任取），指数为二。所有整数特征向量都在该和内，所以不可能组成整个整格的基；在有理格中则可除以二。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5 解答。** 二球面的约化偶次群由 $\beta$ 生成，奇次群为零。次数 $d$ 的自映射在 $\widetilde K^0(S^2)$ 上乘 $d$：它在普通二次上同调上乘 $d$，而球面上的整格经特征标单射。故余纤维长正合列在有关位置是
$$
0\longrightarrow\widetilde K^0(M)\longrightarrow
\mathbb Z\xrightarrow{\cdot d}\mathbb Z
\longrightarrow\widetilde K^1(M)\longrightarrow0 .
$$
于是 $\widetilde K^0(M)=0$，$\widetilde K^1(M)=\mathbb Z/d$。有理普通胞腔上同调在这两胞腔之间的微分也是乘 $d$，此时为同构，故约化有理上同调在两种奇偶次都为零；两个约化特征标都是零群之间的同构。绝对 $K^0(M)$ 另有由单位产生的 $\mathbb Z$（到基点的限制由平凡丛截开），对应 $H^0(M;\mathbb Q)$，因此绝对偶次特征标并不是零映射。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解答。** 从偶部的 $1$ 出发，外乘给 $\overline a e_1^\vee+\overline b e_2^\vee$；从 $e_1^\vee\wedge e_2^\vee$ 出发，内乘给 $a e_2^\vee-b e_1^\vee$。故所求矩阵和它的伴随为
$$
A=\begin{pmatrix}\overline a&-b\\ \overline b&a\end{pmatrix},
\qquad
A^*=\begin{pmatrix}a&b\\-\overline b&\overline a\end{pmatrix}.
$$
矩阵相乘，两条对角元都是 $|a|^2+|b|^2$，非对角项如 $-ab+ba$ 相消。奇到偶就是 $A^*$，单位球面上它恰给出逆。零向量处 $A=0$，所以这里用的是相对类，不是圆盘内部处处有同构。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解答。** 令 $R=\mathbb Z[x]/(x^{m+1})$，其中 $x=1-[\gamma]$。平凡丛的外幂交替和是 $(1-1)^r=0$，且底空间 $K^1=0$。于是 (20.6) 在偶次给投影拉回的环同构 $R\cong K^0(S(E))$；奇次则由连接映射 $\partial_E$ 同构到整个乘法的核 $R$，因为那份乘法是零。后一组同构只陈述加法，故 $K^1(S(E))\cong\mathbb Z^{m+1}$。两个答案不是都由投影拉回得到；底的奇次群甚至是零。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解答。** $e=(1-[\gamma^\vee])^2$，乘以单位 $[\gamma]^2$ 后得到 $([\gamma]-1)^2=x^2$。在 $R=\mathbb Z[x]/(x^3)$ 中，商为 $\mathbb Z[x]/(x^2)$，由投影拉回给出 $K^0$ 的环。乘 $x^2$ 将 $a+bx+cx^2$ 送到 $a x^2$，这是零当且仅当 $a=0$；所以 $\partial_E$ 识别的核是 $(x)=\mathbb Zx\oplus\mathbb Zx^2$，也就是 $K^1$。不能把核说成只由 $x^2$ 生成，因为 $x$ 本身已与 $x^2$ 相乘为零。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解答。** 在 $R=\mathbb Z[x]/(x^4)$ 中，$e$ 乘上单位 $[\gamma]^5$ 后等于
$$
\bigl((1-x)^2-1\bigr)\bigl((1-x)^3-1\bigr)=6x^2-9x^3.
$$
该元素生成的理想是由 $6x^2-9x^3$ 和 $6x^3$ 张成的整数子群，因为再乘 $x$ 的两次方已为零。对基 $(x^2,x^3)$，两列关系形成矩阵 $\begin{pmatrix}6&0\\-9&6\end{pmatrix}$。把第一行加到第二行，接着交换两行并把新第一行的两倍加到第二行，得到 $\begin{pmatrix}-3&6\\0&12\end{pmatrix}$。再把第一列的两倍加到第二列并调整首行符号，化为 $\operatorname{diag}(3,12)$。所以
$$
K^0(S(E))\cong\mathbb Z^2\oplus\mathbb Z/3\oplus\mathbb Z/12
$$
作为加法群。两个旧对角的 6 并不单独给出不变因子，非对角的 $-9$ 也参与整数消元。若 $a+bx+cx^2+dx^3$ 被 $6x^2-9x^3$ 杀掉，先比较 $x^2$ 次得 $6a=0$，再比较 $x^3$ 次得 $6b=0$。故核为 $\mathbb Zx^2\oplus\mathbb Zx^3$，给出 $K^1$。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解答。** 底空间的两个群为 $K^0(S^1)=\mathbb Z$、$K^1(S^1)=\mathbb Z$；前者由秩给出，后者悬挂为约化二球面的 K 群。平凡线的 Euler 类为零，故 (20.6) 在每个奇偶次都给
$$
0\longrightarrow\mathbb Z\longrightarrow K^i(S(E))
\longrightarrow\mathbb Z\longrightarrow0 .
$$
取右端生成元的一次提升，就给加法分裂，所以两个群各是 $\mathbb Z^2$。底的奇次群不为零；尤其偶次群在投影拉回的那一份 $\mathbb Z$ 之外，还从 $\partial_E$ 到 $K^1(S^1)$ 读出另一个方向。这正是直接套 (20.7) 会漏掉的项。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解答。** $P_E(u)=(u-1)^r$，取 $y=1-t$ 后，(21.2) 给
$$
K^*(X\times\mathbf{CP}^{r-1})\simeq K^*(X)[y]/(y^r).
$$
这里 $y$ 是偶次，基是 $1,y,\ldots,y^{r-1}$；系数按底空间自己的分次乘法相乘，幂次至少 $r$ 的项舍去。因此奇次为各 $K^1(X)y^j$ 的直和，$0\le j<r$。模基结论没有要求底空间偶次自由或奇次消失。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解答。** 把系数写在总空间上，(21.3) 给
$$
u^2-[\pi^*E]u+[\pi^*\det E]
=(u-t)(u-[Q]).
$$
比系数得 $[Q]=[\pi^*E]-t$、$t[Q]=[\pi^*\det E]$。由于行列式线类是单位，
$$
t^{-1}=\bigl([\pi^*E]-t\bigr)[\pi^*\det E]^{-1}.
$$
所以逆元已在线性基展开内；加入它作独立变量只会引入一个冗余生成元及其关系。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解答。** 在 $\mathbb Z[x]/(x^3)$ 中，两根为
$$
1-(1-x)^2=2x-x^2,\qquad 1-(1-x)^5=5x-10x^2 .
$$
它们的和是 $7x-11x^2$，积模 $x^3$ 恰是 $10x^2$。故
$$
K^0(\mathbf P(E))=\mathbb Z[x,y]/(x^3,\ y^2-(7x-11x^2)y+10x^2).
$$
首一关系把任何类唯一约到两行，因此偶次加法基是 $1,x,x^2,y,xy,x^2y$。模基的奇次版本中，所有系数来自 $K^1(\mathbf{CP}^2)=0$，所以 $K^1(\mathbf P(E))=0$。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解答。** 将 $R_3$ 的生成元送到 $R_1$ 中的 $x,y+x$，因 $(y+x)^2=y^2+2xy=3xy$ 而 $x(y+x)=xy$，满足原关系。从 $R_1$ 向 $R_3$ 反送 $x,y-x$，同样满足关系，两代换互为逆。与 $R_0$ 比较时，抽象环本身给出幂零根 $I$ 与子群 $2I^2$，无需固定生成元。$R_0$ 中所有 $I$ 元平方都在 $2I^2$；$R_3$ 中 $y^2=3xy$ 不在这个子群，因为 $I^2$ 是由 $xy$ 生成的无限循环群。因此不存在环同构。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解答。** 每条 $\ell\subset E_x$ 送到 $\ell\otimes L_x\subset E_x\otimes L_x$，沿底保持纤维；在局部平凡化这是同一个射影空间内的恒等映射。张量 $L^\vee$ 给其连续逆。新重言线拉回后就是 $T\otimes\pi^*L$，故新重言线类为 $t\,\pi^*[L]$。外幂满足 $\bigwedge^j(E\otimes L)\simeq(\bigwedge^j E)\otimes L^{\otimes j}$，代入 (21.1) 后，每一项含 $[L]^j[L]^{r-j}=[L]^r$，证毕。由于线丛类是单位，这个变量替换准确地对应同一个射影丛的两份环表示。

</div>

## 第二十二章

[返回章末习题](22_equivariant_bundles_orbits_and_weight_restriction.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 原来的表示类为 $z^2+z^{-1}$。模三时，$2$ 和 $-1$ 都给余数 $2$，所以只出现权 $2$，重数为二；模二时，两者分别给余数 $0,1$，故平凡角色和非平凡角色各一次。实际维数都是二，限制并不会丢掉维数，只会合并不同方向上的角色。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 权 $-1$ 模三为 $2$，而 $4$ 与 $7$ 都模三为 $1$。因此限制为 $z^2+(2-1)z=z^2+z$；以余数 $0,1,2$ 排列的系数是 $0,1,1$。计算前的 $-z^7$ 是虚表示，即在 Grothendieck 环里作形式差；一个单独的实际表示的权重数才要求非负。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 取 $(u,v)\mapsto(u,u v)$，其中第一个 $u$ 为底点，$v$ 为纤维向量。$u$ 在圆上不为零，故逆为乘 $u^{-1}$。若先施加 $t$ 再映射，纤维结果为 $(t^\ell u)t^k v=t^{k+\ell}u v$，这与先映射再对目标施加作用的结果一致。其底点仍为 $t^\ell u$，所以确为等变丛同构。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 在边界上由练习 22.3 取 $k=0$，乘底点 $u$ 给所求同构。到盘心 $u=0$ 时这张映射本身不可逆。并且不存在别的等变延伸同构：盘心是固定点，任何等变丛同构限制到该纤维必为从平凡表示到权 $\ell$ 表示的同构，而 $\ell\ge1$，两个圆周角色不同，无法同构。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 平均一个联络使之 $G$-不变。对给定 $(x,s)$，从 $(x,0)$ 沿竖直线移运到 $(x,s)$，得到该点所在纤维与初始纤维的同构；把所有点的这类移运拼起就得到从零端拉回丛到原丛的光滑等变同构。唯一用到的路径是每点预先指定的竖直线，无须比较在 $X$ 里绕行的路径，因此不要求在 $X$ 方向上平坦。

</div>

## 第二十三章

[返回章末习题](23_equivariant_projective_line_two_fixed_points_and_localization.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 模 $z^2-1$ 时，第一对变成 $(2,2z)$；$1,z$ 是剩余表示环的两个独立权，所以不一致。第二对变成 $(z+1,1+z)$，一致。原两坐标的差为 $1+z^3-z-z^2=(z-1)(z^2-1)$，故该对对应 $z+z^2+(z-1)(L-1)=1+z^2+(z-1)L$。在 $L$ 分别取 $1,z^2$ 处代入可恢复两端。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 固定点对 $(1,0)$ 的差为 $-1$。它不可能属于 $(z^\ell-1)$，例如代入 $z=1$ 前者仍为 $-1$，后者的任何倍数都变成零。倒置 $1-z^\ell$ 后，可取
$$
P_0'=\frac{L-z^\ell}{1-z^\ell}.
$$
两端代入 $L=1$ 和 $L=z^\ell$，分别得到 $1,0$。定位后限制是环同构，故这个像为幂等元的类也确实幂等。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** $L$ 为线丛类，故负幂也定义良好。$L^m$ 在两端的值是 $(1,z^{m\ell})$，由限制单射得
$$
h_m=\frac{z^{m\ell}-1}{z^\ell-1}.
$$
当 $m>0$，它为 $1+z^\ell+\cdots+z^{(m-1)\ell}$；当 $m=0$ 时为零；当 $m<0$，为 $-\sum_{j=1}^{-m}z^{-j\ell}$。例如 $h_{-2}=-z^{-\ell}-z^{-2\ell}$。代入 $z=1$ 即为 $m$，故忘却后正好得到 $L^m=1+m(L-1)$，符合 $(L-1)^2=0$ 的普通环关系。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 在赤道，两坐标均非零，一个群元固定该射影点，当且仅当两个坐标同时乘同一标量。因此稳定子是对角 $T\subset T^2$，限制将 $z_0,z_1$ 都送到它的同一个坐标角色。商 $T^2/T$ 仍是赤道圆周，可用两盘和引理 23.1 完全相同的拼接证明，所以两端一致条件为差属于 $(z_1-z_0)$；这也直接由在 Laurent 多项式环里代入 $z_1=z_0$ 得到。重言子线的两端权为 $z_0,z_1$，故关系为 $(L-z_0)(L-z_1)=0$；每个一致对可由常数对和 $L-z_0$ 张成，且差除以 $z_1-z_0$ 后系数唯一，故没有别的关系。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** $L$ 和 $1$ 各在两个固定点有一维纤维，因此秩对都是 $(1,1)$。忘却作用后，它们分别是普通重言子线与普通平凡线。在 $K^0(\mathbf P^1)$ 中，$L-1$ 是非零的约化生成元，亦可用它的行列式（重言子线有非零第一 Chern 类）区分两者。固定点秩忘掉了权与拼接如何配合，而普通底空间的整条线丛仍带有这项几何信息。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1。** 环为 $R[L]/((L-1)(L-z)(L-z^2))$，其中 $R=\mathbb Z[z,z^{-1}]$。$N_2(L)=(L-1)(L-z)$ 在前两点的值为零，在最后一点的值为 $(z^2-1)(z^2-z)=z(z-1)^2(z+1)$。新图的两条切向权是 $z^{-2},z^{-1}$，故 Thom 类的原点值为 $(1-z^2)(1-z)=(z-1)^2(z+1)$。两值确实差单位 $z$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2。** 第一层 $a_0=1$。第二层 $a_1=(z^2-1)/(z-1)=z+1$。第三层的剩余量为
$$
z^4-1-(z+1)(z^2-1)=(z^2-1)(z^2-z).
$$
所以 $a_2=1$。插回 $1+(z+1)(L-1)+(L-1)(L-z)=L^2$，三个限制与题目吻合。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3。** 每个齐次坐标同时乘了公共标量 $\eta(t)$，不会改变射影点，故底作用不变。重言丛的纤维是在环境表示里选出的一条线，环境表示现在张量了角色线 $\mathbb C_\eta$，所以纤维作用也张量该角色，新类为 $\eta L$。新关系为 $\prod_i(\eta L-\eta w_i)=\eta^{n+1}\prod_i(L-w_i)=0$；系数 $\eta^{n+1}$ 是单位，两者等价。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4。** $E_i(w_j)=1$ 当 $i=j$，其余为零。因此其平方、交叉乘积和求和分别有与 $E_i,0,1$ 相同的固定点值。定位后固定点限制是同构，得三组关系。若 $n\ge1$，在原环想要一个只在 $i$ 点为一的类，沿 $i$ 与任意另一点的差就要求某个 $w_i-w_j$ 整除一；但赋值所有角色为一将该差送到零，所以它不是单位。因而这些定位幂等元一般不在整数环中。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5。** 忘却作用把等变平凡丛上的每个角色还原为秩一平凡丛，也把 $L$ 送到普通重言线。于是（24.1）的基变换为 $\mathbb Z[L]/((L-1)^{n+1})$；与第十六章的普通射影空间环及生成元恰好相同，故该映射就是忘却作用。所有固定点处 $L-1$ 的虚秩都是零，但在普通射影空间的环中，$L-1$ 在 $n\ge1$ 时仍是非零元。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1。** 第一份数据正是 $L-1$ 的取值，故可实现。第二份在 $z,t$ 两权之间要求 $t-z$ 整除 $-(z-1)$；若整除，把 $t$ 赋为 $z$ 后右边应为零，但 $1-z\ne0$。因此第二份连必要的边检查都未通过。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2。** 前两值仍为零，故 $a_0=a_1=0$。新第三值为 $(z-1)(z^2-1)$，与 $N_2(z^2)=(z^2-1)z(z-1)$ 只差单位 $z^{-1}$。所以 $a_2=z^{-1}\in R$，代表为 $z^{-1}(L-1)(L-z)$。这次第三步没有遗失重复的因子。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3。** 三个指数点为 $(0,0),(2,0),(0,3)$，不共线，故从任一顶点伸出的两向量都不平行。由第 25.3 节，边因子两两互素；例如 $(2,0)$ 并非本原，不妨碍结论。所有边差在令 $z=t=1$ 时均为零，所以任取两条边，两个理想中的任意和也在该赋值下为零，不可能含一。互素在这里不等于两个理想的和为全环。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4。** 前两项是 $q^2-1,\ q^3-1$，有公共因子 $q-1$。另一方面 $(q^3-1)-q(q^2-1)=q-1$，所以任何公因子都整除 $q-1$，最大公因子正是它（差单位）。第三条是 $t-1$，指数向量 $(0,1)$ 不平行于 $(1,2)$，因此按第 25.3 节分别互素。此例只有在看实际指数方向后才能决定哪些边因子会重复。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5。** 记三权为 $a,b,c$。通分到 $\Delta=(a-b)(a-c)(b-c)$，二次数据的分子为 $a^2(b-c)-b^2(a-c)+c^2(a-b)=\Delta$，一次数据的分子为 $a(b-c)-b(a-c)+c(a-b)=0$。于是分式和分别为一、零，也就是 $x^2$、$x$ 的二次系数。每项分母都有权差，赋值所有角色为一会使分母为零；只可在合并或消去分母得到原整数环的元素后，再做这个赋值。

</div>

## 第二十六章　等变射影线丛的上同调，为什么能由单项式权重读出

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

$m=2$ 非负，存活的都是非负指数的齐次二次单项式，且位于上同调次数零。六个单项式与权依次为
$$
\begin{array}{c|cccccc}
\text{monomial}&z_0^2&z_0z_1&z_0z_2&z_1^2&z_1z_2&z_2^2\\
\text{weight}&1&z^{-1}&z^{-2}&z^{-2}&z^{-3}&z^{-4}
\end{array}
$$
因为线性坐标函数的权是对应坐标线权的逆。所以
$$
\chi_T(\mathcal O(2))=
1+z^{-1}+2z^{-2}+z^{-3}+z^{-4}.
$$
其余上同调次数为零；将 $z$ 送到一得到维数六，等于齐次二次多项式空间的普通维数。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

$\mathcal O(-3)$ 仅有全负指数 $(-1,-1,-1)$，发生在二次上同调，权为 $w_0w_1w_2=z^3$。所以其特征标为 $z^3$，维数一。$\mathcal O(-4)$ 则有三种全负指数 $(-2,-1,-1),(-1,-2,-1),(-1,-1,-2)$，对应权 $z^3,z^4,z^5$。二次的符号为正，其余次数没有上同调，所以
$$
\chi_T(\mathcal O(-4))=z^3+z^4+z^5.
$$
普通维数为三，和一般公式中的 $\binom{3}{2}=3$ 一致。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

次数零只有指标集 $\{1\}$；次数一按 $\{0,1\},\{1,2\}$ 排序；次数二只有 $\{0,1,2\}$。根据按序删除的微分式（26.2），得到复形
$$
0\longrightarrow\mathbb C
\xrightarrow{\binom{1}{-1}}\mathbb C^2
\xrightarrow{(1\ \ 1)}\mathbb C
\longrightarrow0.
$$
第一映射单射，第二映射满射；第二映射的核为 $\{(a,-a):a\in\mathbb C\}$，恰是第一映射的像。因此所有上同调为零。具体单项式的权只作为这一整复形的同一表示权跟随，不改变这项正合性。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

$n=3$。$m=-1$ 处于 $[-3,-1]$，所以所有上同调都为零，Euler 数零。$m=-4$ 恰有唯一的全负指数 $(-1,-1,-1,-1)$；仅 $H^3$ 非零，维数一，Euler 数为负一。$m=-6$ 的全负指数写为 $a_i=-1-e_i$，余下的非负整数和为两，四个变量的组合数 $\binom{5}{3}=10$。因此仅 $H^3$ 维数十，Euler 数为负十。指数群位于次数三，取 Euler 数时符号为负，不能把三者都解释为全局截面维数。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

单项式原权为 $\prod_i w_i^{-a_i}$。改为新权 $\eta w_i$ 后，其权变成 $\eta^{-\sum_i a_i}\prod_i w_i^{-a_i}=\eta^{-m}\prod_i w_i^{-a_i}$。由于 Čech 微分不改变指数，整个复形及各次上同调都整体乘同一角色 $\eta^{-m}$。在非负次数公式中，每个逆权多项式都增加公共因子 $\eta^{-m}$；中间区间各群为零，当然保持；最负区间中 $\prod_i w_i$ 增加因子 $\eta^{n+1}$，而 $h_{-m-n-1}$ 增加 $\eta^{-m-n-1}$，乘积仍为 $\eta^{-m}$。这与重言线权增加 $\eta$、其幂 $L^{-m}$ 增加 $\eta^{-m}$ 的解释一致。

</div>

## 第二十七章　固定点分式怎样精确给出 Euler 特征标与整数配对

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

两个固定点的余切 Euler 因子分别为 $1-z^{-1}$、$1-z$。对三个类分别代入：
$$
\begin{aligned}
\mathcal E(1)&=\frac1{1-z^{-1}}+\frac1{1-z}=1,\\
\mathcal E(L)&=\frac1{1-z^{-1}}+\frac z{1-z}=0,\\
\mathcal E(L^{-1})&=\frac1{1-z^{-1}}+\frac{z^{-1}}{1-z}=1+z^{-1}.
\end{aligned}
$$
化成同一分母 $z-1$ 后立即核对各式。由上一章 $\mathcal O(0)$ 仅有一维常数截面，$\mathcal O(-1)$ 各群皆零，$\mathcal O(1)$ 仅有两个坐标函数截面，权分别为一、$z^{-1}$。故三种读数与直接 Čech 计算吻合。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

$n=2,m=-5$，故负次数步骤中的 $b=-m-n-1=2$，符号为正，公共权乘积为 $z^3$。由（27.4）的负次数改写并用（27.1），
$$
\chi_T(\mathcal O(-5))=z^3 h_2(1,z,z^2)
=z^3(1+z+2z^2+z^3+z^4).
$$
这是一个有限 Laurent 多项式，而非某一项选择展开方向时得到的无限级数。其普通维数为六，吻合上一章全部负指数的顶次上同调计数。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

记 $h_1,h_2$ 为逆权的完全齐次多项式。若 $a_0+a_1L+a_2L^2=0$，分别在第二槽与 $1,L^{-1},L^{-2}$ 配对。由（27.8）得到 $a_0=0$、$a_0h_1+a_1=0$、$a_0h_2+a_1h_1+a_2=0$，逐式给 $a_0=a_1=a_2=0$。这一推导在整数表示环内完成。设全部权为一，三变量 $h_1=3,h_2=6$，矩阵成为
$$
\begin{pmatrix}1&3&6\\0&1&3\\0&0&1\end{pmatrix},
$$
行列式为一。即使固定点分式在权一处表达出零分母，这个整矩阵仍有限且完美。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

令
$$
g_0=1,\qquad g_1=L^{-1}-h_1,\qquad
g_2=L^{-2}-h_1L^{-1}+(h_1^2-h_2).
$$
把它们在 $(1,L^{-1},L^{-2})$ 基下的坐标作列，得到
$$
\begin{pmatrix}
1&-h_1&h_1^2-h_2\\
0&1&-h_1\\
0&0&1
\end{pmatrix}.
$$
与（27.8）的三阶矩阵相乘，结果为单位矩阵：第一列不变，第二列的最上项 $-h_1+h_1$ 相消，第三列的最上项 $h_1^2-h_2-h_1^2+h_2$ 与中间项 $-h_1+h_1$ 均相消。因此 $B(L^i,g_j)=\delta_{ij}$。这就是整配对的具体对偶基，没有用任何非单位的逆。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

所有权送一后，若 $m\ge0$，完全齐次多项式数值为 $\binom{n+m}{n}$。若 $-n\le m\le-1$，积 $(m+1)\cdots(m+n)$ 含零因子，广义二项式为零；若 $m\le-n-1$，这 $n$ 个因子皆负，取相反数后相乘为 $(-m-1)\cdots(-m-n)$，故广义二项式为 $(-1)^n\binom{-m-1}{n}$，与（26.6）最后一行一致。$n=3,m=-5$ 时，普通 Euler 数为
$$
\binom{-2}{3}=\frac{(-4)(-3)(-2)}{6}=-4,
$$
或由 $H^3$ 的维数 $\binom43=4$ 得到负四。所有权为一时，各固定点余切 Euler 因子的每个 $1-w_i/w_j$ 都为零，分式本身不能求值。必须先在分式域中合并并证明结果属于整数表示环，随后才对整 Laurent 结果实施基变换。

</div>

## 第二十八章　射影空间的对角线，为什么会给出整数对偶基

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

由 $L\otimes Q=\det V$ 得 $Q^\vee=L/(w_0w_1)$，这里除法表示与可逆角色 $(w_0w_1)^{-1}$ 张量。因而对角线交错和为 $1\boxtimes1-L\boxtimes L/(w_0w_1)$，$D_1=-L/(w_0w_1)$。环关系给 $L^2=(w_0+w_1)L-w_0w_1$，由 $\mathcal E(L)=0$、$\mathcal E(1)=1$ 得 $\mathcal E(L^2)=-w_0w_1$，于是 $\mathcal E(LD_1)=1$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

由（28.2）知 $D_2=e_2-e_1 L^{-1}+L^{-2}$。记 $h_m$ 为 $V^\vee$ 权的完全齐次多项式，则
$$
\begin{aligned}
\mathcal E(D_2)&=e_2-e_1h_1+h_2=0,\\
\mathcal E(LD_2)&=e_2\cdot0-e_1+h_1=0,\\
\mathcal E(L^2D_2)&=e_2\cdot0-e_1\cdot0+1=1 .
\end{aligned}
$$
第一式用 $h_1=e_1$、$h_2=e_1^2-e_2$；其余各项用 $H^*(\mathcal O(-1))=H^*(\mathcal O(-2))=0$ 与非负扭转的读数。这正是第三条整对偶基的三个坐标。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

因为第一条坐标线不等于第二条，截面值 $s$ 在商空间中非零。取一个对偶向量 $\alpha$ 使 $\alpha(s)=1$；若要同伦本身也等变，可将 $\alpha$ 在 $T$ 上平均，因为 $s$ 是固定点纤维中的不动向量，平均后仍满足该等式。令 $H$ 为左乘 $\alpha$ 的外乘算子，则
$$
\iota_s H(\xi)+H\iota_s(\xi)=\alpha(s)\xi=\xi.
$$
故纤维复形可缩，偶次表示与奇次表示的交错和为零。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

忘权后，$[Q^\vee]=3-L^{-1}$，故 $D_1=L^{-1}-3$。又 $Q$ 秩为二，由行列式序列 $\det Q=L^{-1}$，所以 $D_2=\det Q^\vee=L$。公式（28.2）给的另一个表示是 $3-3L^{-1}+L^{-2}$。乘 $L^2$ 后，它与 $L$ 的差变成 $3L^2-3L+1-L^3=(1-L)^3$，在 $\mathbb{CP}^2$ 的 K 环里为零；因 $L^2$ 可逆，两份表示相等。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

在普通 $\mathbb{CP}^1$ 上 $Q^\vee=L$，故对角线类为 $1\boxtimes1-L\boxtimes L$。沿对角线拉回得 $1-L^2=(1-L)(1+L)=2(1-L)$，因为 $(1-L)^2=0$。Euler 读数为 $2(\mathcal E(1)-\mathcal E(L))=2$。这里拉回的是由向量丛复形表示的 K 类，所以交错求和仍包括零截面上高阶外幂的项；不能把它仅当成结构层的零次普通拉回来算。

</div>

## 第二十九章　一个 Euler 多项式，怎样读回射影空间的整数 K 类

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

在 $-1$ 的零、一次、二次后向差分分别为 $4,\ 4-1=3,\ 4-2\cdot1+0=2$。故 $a=2+3\eta+4\eta^2$，且 $P_a=2B_2+3B_1+4B_0$。读数在这三个位置分别为四、一、零，和原数据一致。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

由（29.3），$P_{\eta^2}=B_1(k)=k+1$，$P_{\eta^3}=B_0(k)=1$；两类都含 $\eta$ 因子，秩为零。两道独立超平面截出一条 $\mathbb{CP}^1$，第三道则只留一个点。它们的结构层 Koszul 交错和分别为 $\eta^2,\eta^3$；扭转到直线上给 $k+1$，扭转到点仍给一。K 秩零的意思是在环境 $\mathbb{CP}^3$ 的一般点上没有剩余秩，不是否认直线或点上有读数。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

$Q=2+\eta$，所以 $P_Q(1)=2B_2(1)+B_1(1)=2\cdot3+2=8$。$L^{-1}=1+\eta+\eta^2$，所以 $P_{L^{-1}}(1)=3+2+1=6$（也就是 $\mathcal O(2)$ 的 Euler 数）。它们在 $k=0$ 时同为三，却分别是秩二和秩一。一般由最高次数项而不是某个单点值读取秩。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

所有这些类都有秩一，且 $\det(1+r\eta^2)$ 是平凡线丛，因为 $\eta^2=1-2L+L^2$ 的虚行列式为 $L^{-2}\otimes L^2$，再取 $r$ 次张量幂仍然平凡（$r<0$ 用对偶）。若有实际秩一丛表示这个类，它与自身行列式相同，所以类必须为 $1$。在整数基里 $\eta^2$ 非零且没有挠，因而 $r=0$；反过来 $r=0$ 由平凡线丛代表。Euler 多项式为 $B_n(k)+rB_{n-2}(k)$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

三个值为 $\binom32=3,\binom22=1,\binom12=0$。后向差分在 $-1$ 为 $3,2,1$，故系数按 $1,\eta,\eta^2$ 的次序排列为 $1,2,3$。由 $\eta^3=0$，$1+2\eta+3\eta^2=(1-\eta)^{-2}=L^{-2}$。它扭上 $L^{-k}$ 给 $\mathcal O(k+2)$，Euler 数为 $\binom{k+4}{2}$，同样覆盖负整数扭转。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解 30.1。** $T_{z^4}=S^4$ 是等距嵌入，核为零，值域补为 $\operatorname{span}(e_0,e_1,e_2,e_3)$，故指数为 $-4$。$T_{z^{-3}}=(S^*)^3$ 把 $e_{n+3}$ 送到 $e_n$，所以满射，核为 $\operatorname{span}(e_0,e_1,e_2)$，指数为 $3$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解 30.2。** 先按两个算子的次序作用，若 $n\ge k$，两条路线都得到 $e_{n+j-k}$。若 $n<k$，第一条路线立即把 $e_n$ 丢掉，而直接相乘剩下 $e_{n+j-k}$ 当且仅当 $n+j\ge k$。因此差只在 $\max(0,k-j)\le n<k$ 时非零，像为互异的 $-e_{n+j-k}$，秩为 $\min(j,k)$。反过来先前移再后移，恰按 $n+j\ge k$ 决定是否有输出，因此 $(S^*)^k S^j=T_{z^{j-k}}$，差为零。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解 30.3。** $|a|<1$ 时，符号经 $z-ta$ 与 $z$ 作无零同伦，故指数为 $-1$。算子无核：$a=0$ 时为前移；$a\ne0$ 时从常数项开始递推，$S u=a u$ 迫使各系数为零。余核由 $S^*v=\bar a v$ 给出，向量系数为 $(1,\bar a,\bar a^2,\ldots)$ 的倍数，确实平方可和。$|a|=1$ 时符号在 $z=a$ 为零，依近似核判据不 Fredholm。$|a|>1$ 时 $S-aI=-a(I-S/a)$，由范数收敛的几何级数可求逆，指数为零。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解 30.4。** 因子 $z-2$ 经 $t z-2$（$t$ 从一减到零）变到常数 $-2$，因为 $|tz|\le1$。因子 $z-1/3$ 经 $z-t/3$、$z+i/2$ 经 $z+it/2$ 各变到 $z$，始终不取零。因此总绕数为 $0+2+1=3$，指数为 $-3$。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解 30.5。** 乘积 $T_fT_g$ 与 $T_{fg}$ 相差紧算子，所以它的指数是 $-\operatorname{wind}(fg)=\operatorname{ind}T_f+\operatorname{ind}T_g$。因为取共轭和取倒数都令绕数变号，$T_{\bar f}$、$T_{1/f}$ 的指数同为 $-\operatorname{ind}T_f$。第一项也可由 $T_{\bar f}=T_f^*$ 得到；两算子本身一般不等。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** 行列式为 $z$，故虚类为 $\beta$、指数为 $-1$。算子在 $(u,v)$ 上作用为 $(S^2u+v,S^*v)$。若输出为零，$v$ 为常数，而 $S^2u$ 常数与一次系数都为零，因此 $v=u=0$。余核是伴随的核，由 $S^{*2}a=0,a+Sb=0$，得 $a$ 是 $e_1$ 的倍数、$b$ 是 $-e_0$ 的同倍数。将右上角改为零后，核由 $(0,e_0)$ 生成，余核由 $(e_0,0),(e_1,0)$ 生成，两个维数从 $(0,1)$ 变成 $(1,2)$，指数不变。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** 压缩为 $(u,v)\mapsto(u+Sv,S^*u+v)$。对任意 $v$，令 $u=-Sv$，则第一项为零，第二项等于 $-S^*Sv+v=0$。这给出一份完整 Hardy 空间大小的核；实际上第一项为零已迫使此形式。算子自伴，故值域的正交补就是同一无限维核，尤其它不可能是 Fredholm。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** 原行列式相位走一圈的净增量为 $2\pi d$。现在沿原圆周走 $m$ 圈（$m<0$ 即反向），所以新绕数为 $md$，指数为 $-md$，虚类为 $md\,\beta$。$m=0$ 时 $G_m$ 为恒定可逆矩阵，指数与虚类均为零。$m=-1$ 时拼接整数和指数均取反。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** 上界由投影的范数为一和 $K=0$ 得到。对任意 $\zeta$，选单位向量 $v$ 使 $\|G(\zeta)v\|=\|G(\zeta)\|_{\mathrm{op}}$。Poisson 核集中性给 $\|T_G(k_{r,\zeta}v)-k_{r,\zeta}G(\zeta)v\|\to0$；而 $k_{r,\zeta}v$ 弱趋零，故紧算子的输出范数趋零。于是 $\|T_G+K\|\ge\|G(\zeta)\|_{\mathrm{op}}$，对所有 $\zeta$ 取上确界即可。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** 写 $v=v_0e_0+Sw$，其中 $w=S^*v$。加秩一项 $K(u,v)=(v_0e_0,0)$ 后，输出为 $(Su+v_0e_0,w)$。由于 $Su\perp e_0$ 且 $S$ 保范数，输出范数平方为 $\|u\|^2+|v_0|^2+\|w\|^2=\|u\|^2+\|v\|^2$。任给输出 $(a,b)$，取 $u=S^*a$、$v=a_0e_0+Sb$ 就能得到它，所以算子满射且酉。

</div>
