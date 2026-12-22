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
