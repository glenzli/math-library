# 第二十八章　自由分解里的那一项李括号从哪里来

交换的多项式变量可以直接用 Koszul 复形消去。但在包络代数里，先处理一个变量、再处理另一个变量，和反过来做会差一个李括号。如果仍沿用交换情形的微分，第二次应用微分时就留下这个差。Chevalley–Eilenberg 复形把括号作为较低过滤层的修正：微分平方为零可以从相邻两项在 bar 复形中的交换读出来，正合性则在过滤的最高层回到交换 Koszul 复形。这两件事各需一个证明，不能把平方为零当成正合。

## 28.1　包络代数与短链群

令 $k$ 为特征零的域，$\mathfrak g$ 为有限维李代数。写 $A=U(\mathfrak g)$，取增广 $\epsilon:A\to k$ 使 $\mathfrak g$ 全部作用为零。左 $A$-模 $k$ 就是这个平凡模。令 $K_q=A\otimes_k\bigwedge^q\mathfrak g$，$K_0=A$。下面省略外积中已被删掉的位置，剩下的因子仍保持原次序；记 $\widehat{x_i}$ 为略去第 $i$ 个因子。

**定义 28.1（Chevalley–Eilenberg 微分）。** 对 $\omega=x_1\wedge\cdots\wedge x_q$，设
$$
\begin{aligned}
d(a\otimes\omega)
={}&\sum_i(-1)^{i+1}a x_i\otimes
  x_1\wedge\cdots\wedge\widehat{x_i}\wedge\cdots\wedge x_q\\
&+\sum_{i<j}(-1)^{i+j}a\otimes
[x_i,x_j]\wedge x_1\wedge\cdots\wedge\widehat{x_i}\wedge
\cdots\wedge\widehat{x_j}\wedge\cdots\wedge x_q .
\end{aligned}
\tag{28.1}
$$
第一行左系数 $a$ 的右边乘 $x_i$，因此整个式子仍是左 $A$-线性的；第二行特意把括号放在所有保留因子之前。对于 $q=2$，微分为 $ax\otimes y-ay\otimes x-a\otimes[x,y]$。再施加 $d$ 正好得到 $a(xy-yx-[x,y])=0$，说明这一修正来自包络代数的定义关系。

## 28.2　反对称化把所有符号一次核对

记 $A_+=\ker\epsilon$。用增广 bar 链群 $B_q=A\otimes_k A_+^{\otimes q}$，记元素为 $a|a_1|\cdots|a_q$。其微分将相邻两槽合并，合并第 $i,i+1$ 槽带符号 $(-1)^i$，其中 $i=0,\ldots,q-1$，第零槽是 $a$；从增广理想得到的最后增广项为零。先合并位置 $j$ 再合并 $i<j$，与先合并 $i$ 再合并 $j-1$ 相等（相交时是乘法结合律），两种符号相反，故平方为零。这个增广复形在向量空间级还可收缩：$k$ 到零次的同伦取单位映射，其他次数取
$$
a|a_1|\cdots|a_q\ \longmapsto\
1|(a-\epsilon(a)1)|a_1|\cdots|a_q .
$$
在 $d s+s d$ 中，第一项留下 $(a-\epsilon(a)1)|a_1|\cdots|a_q$；在增广理想中 $a a_1$ 的增广为零，故两个与 $a_1$ 合并的项另留下 $\epsilon(a)1|a_1|\cdots|a_q$，其余合并两两相消。零次由单位映射补回 $\epsilon(a)1$。因此 $B_\bullet\to k$ 是左 $A$ 的自由分解，即便收缩本身并非左 $A$-线性。

**引理 28.2（嵌入 bar 复形）。** 映射
$$
\operatorname{Alt}(a\otimes x_1\wedge\cdots\wedge x_q)
=\sum_{\sigma\in\mathfrak S_q}\operatorname{sgn}(\sigma)
       (a|x_{\sigma(1)}|\cdots|x_{\sigma(q)})
$$
逐次单射，且把式 (28.1) 送到 bar 微分，因此 $d^2=0$。

**证明。** 取 $\mathfrak g$ 的一份有序基；PBW 定理使它在 $A_+$ 中仍线性独立。每个递增外积的交替张量含一份只属于它的递增张量，系数为一，故单射。合并第零槽时，原来第 $i$ 个因子移到最左，符号贡献为 $(-1)^{i-1}$，恰得 (28.1) 第一行。内部合并时，固定原来的 $i<j$，将 $x_i,x_j$ 紧邻放进两种相反顺序的排列配对；两项合并成 $x_i x_j-x_j x_i=[x_i,x_j]$。把这对移到最前先产生 $(-1)^{i+j-3}$。若在第 $r,r+1$ 槽合并，移动整对穿过 $r-1$ 个保留因子不改变符号，bar 合并给 $(-1)^r$；合并成单独的括号后，将它从最前移到第 $r$ 处应计 $(-1)^{r-1}$，二者相比留下固定的 $(-1)^{i+j}$。其余位置的排列正是剩余交替和。因此 bar 微分的像就是式 (28.1) 的交替张量；这也说明该式在外积上定义良好。由单射与 bar 的平方为零，得所求。$\square$

## 28.3　过滤最高层只看交换 Koszul 微分

**定理 28.3（自由分解）。** 增广复形 $K_\bullet\to k$ 正合，因此是平凡左 $A$-模的自由分解。

**证明。** 用包络代数的 PBW 长度过滤 $F_m A$，负下标取零；在链群中令 $F_mK_q=F_{m-q}A\otimes\bigwedge^q\mathfrak g$。在式 (28.1) 中，乘 $x_i$ 最多增加一个 PBW 次数，同时外积次数减少一；括号项的 PBW 次数不变，故降低总度一。PBW 定理给 $\operatorname{gr}A=\operatorname{Sym}(\mathfrak g)$，所以总度 $m$ 的伴随分次复形，其微分就是 $\delta=\sum_i X_i\iota_i$。这里 $X_i$ 是基 $e_i$ 对应的多项式变量，$\iota_i$ 是按该基的对偶坐标缩并。

在伴随分次复形定义 $h=\sum_i(\partial/\partial X_i)\varepsilon_i$，其中 $\varepsilon_i$ 在外积左边添 $e_i$。由 $\iota_i\varepsilon_j+\varepsilon_j\iota_i=\delta_{ij}I$ 及 $\partial X_i/\partial X_j=\delta_{ij}$，展开得到
$$
\delta h+h\delta
=\sum_i X_i\frac{\partial}{\partial X_i}+\sum_i\varepsilon_i\iota_i .
$$
在多项式次数 $m-q$、外积次数 $q$ 处，右边正是 $mI$，因为第二和式按占用数数出 $q$。当 $m>0$ 时用 $h/m$ 收缩，故这一层正合；当 $m=0$ 时只剩零次常数到增广 $k$ 的恒等。

对原复形中的任一增广闭链，取它的最高过滤级；其最高项是伴随分次复形的闭链，故是边界。选取这份边界原像在原复形的代表，减去其微分便降低过滤级。任一链是有限和，且过滤从零开始，这一过程在有限步后耗尽原链。因此原复形正合。链群按外积基自由生成，定理得证。$\square$

这里用到的 PBW 可参看[Pavel Etingof，Lie Groups and Lie Algebras，第 13 讲](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=74)。消去最高层不使用过滤完成或无限求和。

## 习题

[查看本章题解](SOLUTIONS.md#第二十八章)

<div data-mb-exercise="ch28-ex01">

**练习 28.1。** 写出 $d(a\otimes x\wedge y\wedge z)$ 的六项。以平凡右模 $k$ 张量后，再应用一次微分，说明剩下的三个二重括号为何消失。

</div>

<div data-mb-exercise="ch28-ex02">

**练习 28.2。** 对二维阿贝尔李代数的基 $e,f$ 和相应变量 $X,Y$，核算 $X\otimes f-Y\otimes e$ 是闭链，并用定理 28.3 的 $h/m$ 算出一个边界原像。

</div>

<div data-mb-exercise="ch28-ex03">

**练习 28.3。** 若 $[x,y]=z$，分辨 $d(1\otimes x\wedge y)$ 中各项的总过滤次数。若只用 PBW 次数而不计外积次数，原微分是否保持过滤？

</div>

<div data-mb-exercise="ch28-ex04">

**练习 28.4。** 对李代数同态 $F:\mathfrak g\to\mathfrak h$，写出两个增广复形之间的自然链映射，说明何种意义下它与包络代数作用相容。

</div>

<div data-mb-exercise="ch28-ex05">

**练习 28.5。** 用该自由分解直接算出 $\operatorname{Tor}^{U(\mathfrak g)}_1(k,k)$；说明为何结果只保留去掉全部括号后仍存在的方向。

</div>
