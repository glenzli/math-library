# 第十章　连续实值函数与度量化

正规空间允许我们用两个不交开集分隔闭集。若希望用一个连续函数来记录分隔，则还要在 $0$ 与 $1$ 之间放入足够多的层次。把邻域按二进分数排列，能逐级做到这一点。有了这样的函数，还可以延拓闭子集上的函数，并在有可数基时用一列函数把空间的点与开集同时编码进一个度量。

## 10.1 Urysohn 引理

设 $X$ 正规，$A,B$ 为不交闭集。要找连续 $f:X\to[0,1]$，使 $f|_A=0$、$f|_B=1$。令 $D$ 为 $[0,1]$ 内的二进分数，置 $U_1=X\setminus B$，用第 5 章的闭集缩邻域条件取 $U_0$ 开，使 $A\subseteq U_0\subseteq\overline U_0\subseteq U_1$。递归在每两个已相邻的二进分数 $r<s$ 的中点加入开集 $U_{(r+s)/2}$，满足
$$
\overline U_r\subseteq U_{(r+s)/2}\subseteq\overline U_{(r+s)/2}\subseteq U_s.
$$
该条件再次来自正规性。由递归及包含的传递性，对所有 $r<s$ 都有 $\overline U_r\subseteq U_s$。

令 $f(x)=\inf\{r\in D:x\in U_r\}$，若集合为空则取 $1$。这在 $A$ 上给 $0$，在 $B$ 上给 $1$。对 $0<a\le1$，$\{f<a\}=\bigcup_{r<a}U_r$。对 $0\le a<1$，
$$
\{f>a\}=\bigcup_{\substack{r\in D\\a<r<1}}\bigl(X\setminus\overline U_r\bigr).
$$
若 $f(x)>a$，选 $a<r<s<f(x)$，则 $x\notin U_s$，故 $x\notin\overline U_r$。若 $x\notin\overline U_r$，它不在任何 $U_q$（$q\le r$）中，故 $f(x)\ge r>a$。在这些范围外，涉及的逆像为空集或全集。开射线生成实直线拓扑，故 $f$ 连续。这就是 Urysohn 引理。

## 10.2 Tietze 延拓

设 $A$ 是正规空间中的闭集，$u:A\to[-M,M]$ 连续。$M=0$ 时延拓为零。若 $M>0$，$A_+=\{a:u(a)\ge M/3\}$ 与 $A_-=\{a:u(a)\le -M/3\}$ 是 $X$ 中的不交闭集。用 Urysohn 引理构造 $v:X\to[-M/3,M/3]$，在 $A_+$ 上取 $M/3$、在 $A_-$ 上取 $-M/3$。于是对每个 $a\in A$，有 $|u(a)-v(a)|\le 2M/3$。在两个闭片上减去的是与 $u$ 同号的端值；在两闭片之外，两项各自的绝对值至多 $M/3$。

对余项重复这一构造。第 $n$ 轮在全空间得到连续函数 $v_n$，其值的绝对值不超过 $(M/3)(2/3)^n$，加上它后在 $A$ 上的余项至多 $M(2/3)^{n+1}$。因此部分和在全空间一致收敛，极限 $V$ 连续：给定 $\varepsilon>0$，先取部分和使一致尾误差小于 $\varepsilon/3$，再由这一个有限和的连续性控制点附近的差。函数值的绝对值由几何级数界为 $M$，余项趋零给出 $V|_A=u$。

若 $u:A\to\mathbb R$ 无界，先延拓 $u/(1+|u|)$ 得到 $V:X\to[-1,1]$。集合 $\{|V|=1\}$ 闭且与 $A$ 不交，用 Urysohn 引理选连续 $g:X\to[0,1]$，在 $A$ 上为 $1$，在该闭集上为 $0$。则 $gV$ 的值都在 $(-1,1)$，并在 $A$ 上仍等于 $u/(1+|u|)$。因而 $gV/(1-|gV|)$ 是 $u$ 的连续延拓。

## 10.3 可数基给出一个度量

**Urysohn 度量化定理。** 第二可数的正则 $T_1$ 空间可度量化。

由第 5 章，第二可数加正则 $T_1$ 蕴含正规。固定可数开集基 $(B_i)$。对每对满足 $\overline{B_i}\subseteq B_j$ 的基成员，用 Urysohn 引理取一个函数，在 $\overline{B_i}$ 上为 $1$、在 $X\setminus B_j$ 上为 $0$。把这些函数排成 $(f_n)_{n\ge1}$，若它们只有有限个，可在尾部加零函数。对给定 $x\in O$，先选 $B_j$ 使 $x\in B_j\subseteq O$，由正则性在 $B_j$ 内缩一层开邻域，再从这层内选基成员 $B_i$ 含 $x$，于是 $\overline{B_i}\subseteq B_j$。相应的 $f_n$ 在 $x$ 为 $1$，在 $X\setminus O$ 为 $0$。特别地，取 $O=X\setminus\{y\}$，它能区分 $x\ne y$。

定义
$$
d(x,y)=\sum_{n\ge1}2^{-n}|f_n(x)-f_n(y)|.
$$
各项非负且级数收敛。函数区分点给出非退化性，对称性及三角不等式逐项成立，所以 $d$ 是度量。给定 $x$，$d(x,-)$ 是连续的，因为尾和一致有界且趋零，前面每个有限和连续。故 $d$-球在原拓扑下开。反向，若 $x\in O$ 且 $O$ 原先开，取上述 $f_n$。对 $y\notin O$，第 $n$ 项就使 $d(x,y)\ge2^{-n}$，故半径 $2^{-n}$ 的 $d$-球含在 $O$ 中。于是两个拓扑相同。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="normal-closed-neighborhood">

**练习 10.1.** 对正规空间中闭集 $A$ 与含 $A$ 的开集 $O$，直接用 Urysohn 引理找到开集 $V$ 满足 $A\subseteq V\subseteq\overline V\subseteq O$。

</div>

<div data-mb-exercise="normal-interval-extension">

**练习 10.2.** 在正规空间中把闭集 $A$ 上取值于 $[0,1]$ 的连续函数延拓为取同一值域的函数。

</div>

<div data-mb-exercise="metrization-weighted-cube">

**练习 10.3.** 证明在 $[0,1]^{\mathbb N}$ 上，$d(x,y)=\sum_{n\ge1}2^{-n}|x_n-y_n|$ 给出的拓扑是积拓扑。

</div>
