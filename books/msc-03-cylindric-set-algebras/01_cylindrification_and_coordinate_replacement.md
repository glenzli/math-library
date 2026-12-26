# 第一章　给赋值集合做柱化与坐标替换

给定一条关系，如果只想知道某个横坐标能否接到一条边，就可以沿纵坐标寻找见证。找到之后，把同一个横坐标上的整列都标记出来。对于有许多坐标的赋值，这个动作仍能逐个坐标执行，对应着逻辑中忘掉一个变元的当前取值。本章从这项集合运算出发，证明何时可以交换两个坐标的处理次序，以及如何借助等号把一个坐标的值复制到另一个坐标。

## 1.1 赋值、柱化和对角

取非空底集 $U$ 和非空的变元指标集 $I$。用 $U^I$ 表示从 $I$ 到 $U$ 的全体映射。我们常用 $I=\{0,\ldots,n-1\}$（$n\ge1$），或 $I=\mathbb N_0=\{0,1,2,\ldots\}$。记 $s_i=s(i)$，记 $s[i:=a]$ 为把第 $i$ 坐标改成 $a\in U$ 的赋值，其余坐标取值与 $s$ 相同。赋值集上的布尔运算是并、交和在 $U^I$ 内取补，零元与单位分别是 $0=\varnothing$、$1=U^I$。

**定义 1.1（柱化与对角）。** 对 $X\subseteq U^I$ 和 $i,j\in I$，定义
$$
c_iX=\{s\in U^I:\exists a\in U,\ s[i:=a]\in X\},\qquad
d_{ij}=\{s\in U^I:s_i=s_j\}.
\tag{1.1}
$$
$c_iX$ 称为 $X$ 的第 $i$ 坐标**柱化**，$d_{ij}$ 称为对角。记 $\mathrm{Cs}_I(U)$ 为幂集 $\mathcal P(U^I)$ 配上这些运算和常量得到的**满柱状集合代数**。若它的一个布尔子代数在全部 $c_i$ 下封闭并含全部 $d_{ij}$，就称它为这个底集与指标集上的柱状集合代数。

**例 1.2（从边的集合得到起点与终点）。** 取 $U=\{0,1,2\}$、$I=\{0,1\}$，并令 $X=\{(0,1),(1,2)\}$。对任意 $y\in U$，$(0,y)$ 能把第二坐标改成 $1$ 进入 $X$，$(1,y)$ 能改成 $2$，而 $(2,y)$ 无法进入 $X$。所以 $c_1X=\{0,1\}\times U$。同理，$c_0X=U\times\{1,2\}$。原关系给了哪些顶点有边出去、哪些顶点有边进来。两次柱化把可行的坐标集合扩回 $U^I$，于是仍可在那里做布尔运算。

## 1.2 柱化何时能穿过交与并

**命题 1.3（柱化的基本等式）。** 对任意 $i,j\in I$、任意 $X,Y\subseteq U^I$ 和任意集合索引族 $(X_\lambda)_{\lambda\in J}$，
$$
\begin{aligned}
c_i0&=0,& X&\subseteq c_iX,& c_i(c_iX)&=c_iX,\\
c_i\Bigl(\bigcup_{\lambda\in J}X_\lambda\Bigr)&=\bigcup_{\lambda\in J}c_iX_\lambda,\\
c_i(X\cap c_iY)&=c_iX\cap c_iY,& c_i c_jX&=c_j c_iX .
\end{aligned}
\tag{1.2}
$$

**证明。** $c_i0=0$ 是因为没有见证。对 $s\in X$ 取见证 $s_i$，得 $s\in c_iX$。属于 $c_iX$ 只看除第 $i$ 坐标之外的取值，因为同一组其余坐标对应同一族候选赋值。这就给出 $c_i$ 的幂等性。对并集，存在一个改过的赋值在某个 $X_\lambda$ 中，等价于对某个 $\lambda$ 存在改过的赋值在 $X_\lambda$ 中。空指标族由 $c_i0=0$ 涵盖。

若 $s\in c_i(X\cap c_iY)$，有 $t=s[i:=a]\in X\cap c_iY$。因此 $s\in c_iX$，而 $t\in c_iY$ 蕴含 $s\in c_iY$，因为 $s,t$ 仅可能在第 $i$ 坐标不同。反过来，若 $s\in c_iX\cap c_iY$，选 $t=s[i:=a]\in X$，则这个 $t$ 也在 $c_iY$，所以 $s\in c_i(X\cap c_iY)$。最后，若 $i\ne j$，两个不同坐标的改值可交换，$c_i c_jX$ 和 $c_j c_iX$ 都表达存在一对新值使改过的赋值属于 $X$；若 $i=j$，等式两边相同。$\square$

柱化一般不保持交。以 $U=\{0,1\}$、$I=\{0,1\}$、$X=\{(0,0)\}$、$Y=\{(1,0)\}$ 为例，$c_0(X\cap Y)=0$，而 $c_0X\cap c_0Y=\{(0,0),(1,0)\}$。两个存在性见证可以取不同值，只有在交集里寻找见证才要求同一个值。

**定义 1.4（支持）。** 若赋值 $s,t$ 在 $J\subseteq I$ 上相同总能推出 $s\in X$ 当且仅当 $t\in X$，就称 $J$ 支持 $X$。若 $i\notin J$，则 $c_iX=X$。更一般地，$c_iX=X$ 当且仅当改变第 $i$ 坐标从不影响是否属于 $X$。后一方向从 $c_iX$ 的定义看出。单个坐标都可改动时，跨无穷多个坐标的同时改动仍需另查。

## 1.3 借助对角表示坐标替换

由式 (1.1) 可得 $d_{ii}=1$，$d_{ij}=d_{ji}$。若 $k\notin\{i,j\}$，则
$$
d_{ij}=c_k(d_{ik}\cap d_{kj}).
\tag{1.3}
$$
确实，右边要求选一个值同时等于 $s_i$ 与 $s_j$，由于 $k$ 与 $i,j$ 不同，改值保留这两个坐标，条件就是 $s_i=s_j$。这一推理也适用 $i=j$ 且 $k\ne i$ 的情形。

**命题 1.5（坐标替换是逆像）。** 对 $i\ne j$，定义 $r_{i\leftarrow j}(X)=c_i(d_{ij}\cap X)$。则
$$
s\in r_{i\leftarrow j}(X)\quad\Longleftrightarrow\quad s[i:=s_j]\in X.
\tag{1.4}
$$
因而 $r_{i\leftarrow j}$ 保持所有布尔运算，包括补集。约定 $r_{i\leftarrow i}$ 为恒等运算。

**证明。** 左边的见证必须把第 $i$ 坐标改为当前的 $s_j$，因为改动 $i$ 时第 $j$ 坐标保留。这个唯一候选可行当且仅当它属于 $X$。于是该运算是赋值映射 $s\mapsto s[i:=s_j]$ 的逆像，逆像保持并、交、补与空集、全集。特别地，
$$
c_i(d_{ij}\cap X)\cap c_i(d_{ij}\cap(U^I\setminus X))=0
\qquad (i\ne j).
$$
$\square$

更一般地，对 $\rho\colon I\to I$，令 $S_\rho X=\{s:s\circ\rho\in X\}$。当 $\rho$ 只把 $i$ 送到 $j$ 时，$S_\rho=r_{i\leftarrow j}$。对两个指标映射 $\rho,\eta$，有 $S_\rho(S_\eta X)=S_{\rho\circ\eta}X$，因为 $(s\circ\rho)\circ\eta=s\circ(\rho\circ\eta)$。第三章将用指标置换把二元关系移到不同的坐标对上。

满柱状集合代数的底集、指标和柱化约定可见 Monk 讲义的定义。这里的证明都使用完整赋值空间 $U^I$。[Monk，《Lectures on Cylindric Set Algebras》，§2](https://euclid.colorado.edu/~monkd/monk61.pdf#page=2)

## 习题

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 取 $U=\{0,1\}$、$I=\{0,1\}$、$X=\{(0,1)\}$。写出 $c_0X$、$c_1X$、$c_1c_0X$ 和 $c_0(X\cap d_{01})$。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 定义 $u_iX=U^I\setminus c_i(U^I\setminus X)$。写出其带有“对每个 $a\in U$”的成员条件。对 $U=\{0,1\}$ 与 $I=\{0,1\}$，比较 $u_0d_{01}$ 和 $c_0d_{01}$。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 取 $U=\{0,1\}$ 与 $I=\mathbb N_0$，令 $X$ 是只有有限多个坐标取值 $1$ 的赋值集合。证明每个 $c_iX$ 都等于 $X$，并证明 $X$ 没有有限支持。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 取 $U=\{0,1\}$、$I=\{0,1\}$、$X=\{s:s_0=1\}$。分别求 $r_{0\leftarrow1}(r_{1\leftarrow0}X)$ 和 $r_{1\leftarrow0}(r_{0\leftarrow1}X)$。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 设 $U$ 至少含两个元素，$i\ne j$。在式 (1.3) 中令 $k=i$，计算右边，解释为何指标条件不能省去。

</div>
