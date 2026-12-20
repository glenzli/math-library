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
