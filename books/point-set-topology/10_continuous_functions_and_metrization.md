# 第十章　连续实值函数、延拓与度量化

正规空间可由不交开集分离不交闭集。Urysohn 引理利用按二进分数排列的嵌套开集，构造分别在两闭集上取 $0$ 与 $1$ 的连续函数。由此建立闭子集上连续实函数的 Tietze 延拓定理，并证明相应的可数基度量化定理。

## 10.1 Urysohn 引理

设 $X$ 正规，$A,B$ 为不交闭集。下面构造连续映射 $f:X\to[0,1]$，使 $f|_A=0$、$f|_B=1$。令 $D$ 为 $[0,1]$ 内的二进分数，置 $U_1=X\setminus B$，由第 5 章的正规性邻域收缩条件选取 $U_0$ 开，使 $A\subseteq U_0\subseteq\overline U_0\subseteq U_1$。设已构造以第 $n$ 层网格 $D_n=\{k2^{-n}:0\le k\le2^n\}$ 为指标的开集（初层 $D_0=\{0,1\}$）。在 $D_n$ 内每对相邻指标 $r<s$ 的中点处构造开集 $U_{(r+s)/2}$，满足
$$
\overline U_r\subseteq U_{(r+s)/2}\subseteq\overline U_{(r+s)/2}\subseteq U_s.
$$
该条件由正规性的邻域收缩判据得到，所需逐级选择在选择公理下进行。由逐级构造及集合包含的传递性，对所有 $r<s$ 都有 $\overline U_r\subseteq U_s$。

令 $f(x)=\inf\{r\in D:x\in U_r\}$，若集合为空则取 $1$。所得函数在 $A$ 上取 $0$，在 $B$ 上取 $1$。对 $0<a\le1$，$\{f<a\}=\bigcup_{r<a}U_r$。对 $0\le a<1$，
$$
\{f>a\}=\bigcup_{\substack{r\in D\\a<r<1}}\bigl(X\setminus\overline U_r\bigr).
$$
若 $f(x)>a$，由二进分数的稠密性选取 $r,s\in D$，使 $a<r<s<f(x)$，则 $x\notin U_s$，故 $x\notin\overline U_r$。若 $x\notin\overline U_r$，它不在任何 $U_q$（$q\le r$）中，故 $f(x)\ge r>a$。其余实数参数对应的逆像为空集或全集。开射线生成实直线拓扑，故 $f$ 连续，Urysohn 引理得证。

## 10.2 Tietze 延拓

设 $A$ 是正规空间中的闭集，$u:A\to[-M,M]$ 连续。$M=0$ 时可延拓为常值零函数。若 $M>0$，$A_+=\{a:u(a)\ge M/3\}$ 与 $A_-=\{a:u(a)\le -M/3\}$ 是 $X$ 中的不交闭集。用 Urysohn 引理构造 $v:X\to[-M/3,M/3]$，其在 $A_+$ 上取值 $M/3$、在 $A_-$ 上取 $-M/3$。于是对每个 $a\in A$，有 $|u(a)-v(a)|\le 2M/3$。在两个闭集上，减去的是与 $u$ 同号的端值；在两个闭集之外，两项绝对值均至多为 $M/3$。

对所得余项重复上述构造。以 $n=0,1,\ldots$ 编号，第一次构造对应 $v_0=v$。第 $n$ 个函数是在全空间上得到的连续函数 $v_n$，各点处的绝对值均不超过 $(M/3)(2/3)^n$，加入该函数后在 $A$ 上的余项绝对值至多 $M(2/3)^{n+1}$。因此部分和在全空间一致收敛，极限 $V$ 连续：给定 $\varepsilon>0$，先取一致尾误差小于 $\varepsilon/3$ 的部分和，再由该有限和的连续性控制局部振荡。由几何级数估计，极限函数的绝对值不超过 $M$，余项趋于零意味着 $V|_A=u$。

若 $u:A\to\mathbb R$ 无界，先将 $u/(1+|u|)$ 延拓为 $V:X\to[-1,1]$。集合 $\{|V|=1\}$ 闭且与 $A$ 不交，用 Urysohn 引理取连续 $g:X\to[0,1]$，在 $A$ 上为 $1$，在该闭集上为 $0$。则 $gV$ 的值域包含于 $(-1,1)$，并在 $A$ 上仍等于 $u/(1+|u|)$。因而 $gV/(1-|gV|)$ 是 $u$ 的连续延拓。

## 10.3 Urysohn 度量化定理

**Urysohn 度量化定理。** 第二可数的正则 $T_1$ 空间可度量化。

由第 5 章，第二可数正则 $T_1$ 空间为正规空间。固定一组可数开集基 $(B_i)$。对于每对满足 $\overline{B_i}\subseteq B_j$ 的基成员，用 Urysohn 引理选取一个连续函数，在 $\overline{B_i}$ 上为 $1$、在 $X\setminus B_j$ 上为 $0$。在可数选择下，将该函数族排成序列 $(f_n)_{n\ge1}$，若函数族有限，可在尾部加零函数。对给定的开集 $O$ 与 $x\in O$，先取 $B_j$ 使 $x\in B_j\subseteq O$，由正则性在 $B_j$ 内取闭包包含于其中的开邻域，再在该开邻域中取基成员 $B_i$ 含 $x$，于是 $\overline{B_i}\subseteq B_j$。相应的 $f_n$ 在 $x$ 处取 $1$，在 $X\setminus O$ 为 $0$。特别地，取 $O=X\setminus\{y\}$，相应函数可区分 $x\ne y$。

定义
$$
d(x,y)=\sum_{n\ge1}2^{-n}|f_n(x)-f_n(y)|.
$$
各项非负且级数收敛。函数族分离不同点保证正定性，对称性及三角不等式逐项成立，所以 $d$ 是度量。给定 $x$，$d(x,-)$ 是连续的，因为级数尾和关于第二变量一致趋于零，各有限部分和连续。故 $d$-球在原拓扑中为开集。反向，若 $x\in O$ 且 $O$ 原先开，取上述 $f_n$。对 $y\notin O$，第 $n$ 项保证 $d(x,y)\ge2^{-n}$，故半径 $2^{-n}$ 的 $d$-球包含于 $O$。于是两个拓扑相同。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="normal-closed-neighborhood">

**练习 10.1.** 对正规空间中闭集 $A$ 与含 $A$ 的开集 $O$，利用 Urysohn 引理构造开集 $V$ 满足 $A\subseteq V\subseteq\overline V\subseteq O$。

</div>

<div data-mb-exercise="normal-interval-extension">

**练习 10.2.** 在正规空间中把闭集 $A$ 上取值于 $[0,1]$ 的连续函数延拓为仍取值于该区间的连续函数。

</div>

<div data-mb-exercise="metrization-weighted-cube">

**练习 10.3.** 证明在 $[0,1]^{\mathbb N}$ 上，$d(x,y)=\sum_{n\ge1}2^{-n}|x_n-y_n|$ 给出的拓扑是积拓扑。

</div>
