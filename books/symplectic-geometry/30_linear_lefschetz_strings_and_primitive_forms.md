# 第三十章　反复楔乘同一个辛形式，为什么低次形式能与高次形式一一对应

辛形式可以把一个 $k$ 次外形式变成一个 $(k+2)$ 次外形式。只看维数，难以判断反复楔乘以后会丢掉多少信息。办法是先找它的降次数伴随：每个只升不降的最底部形式都启动一串有限的外形式，串中的每一步可由一个整数系数核对。这个分解说明，逐点的辛线性代数可以把低次和高次完全配对，也给下一章留下一个问题：这个配对是否能穿过闭形式与恰当形式的差别？

## 30.1 上升、下降和次数的交换子

设 $(V,\omega)$ 为 $2n$ 维实辛向量空间。在 Darboux 基的对偶基 $x_1,y_1,\dots,x_n,y_n$ 中，$\omega=\sum_i x_i\wedge y_i$。记 $X_i,Y_i$ 为对应的向量基，定义

$$
L\eta=\omega\wedge\eta,\qquad
\Lambda\eta=\sum_i\iota_{Y_i}\iota_{X_i}\eta,\qquad
H=[\Lambda,L]=\Lambda L-L\Lambda.
\tag{30.1}
$$

**命题 30.1（交换子按次数作用）。** 在 $\bigwedge^kV^*$ 上，$H=(n-k)I$。

**证明。** 在基外积中逐对考察 $(x_i,y_i)$。若这一对一个都没有用到，先楔乘该对再收缩，留下原项；反向次序给零，故贡献 $+1$。若只用到一个，两次序都给零。若两者都用了，先楔乘给零，而先收缩再楔乘留下原项，故贡献 $-1$。不同对之间的偶次数作用可交换，不产生额外交叉项。总和等于 $n$ 减去已选的单形式个数 $k$。

选 Darboux 各单形式为正交归一基，诱导外代数的内积。这时收缩是楔乘的伴随，而且伴随会反转次序，故 $\Lambda=L^*$。令 $P^k=\ker(\Lambda:\bigwedge^kV^*\to\bigwedge^{k-2}V^*)$，称其中元素为本原形式。

## 30.2 每条本原串有一个固定的最高次数

**命题 30.2（本原串的下降系数）。** 若 $\eta\in P^k$，则

$$
\Lambda L^r\eta=r(n-k-r+1)L^{r-1}\eta,\qquad r\ge1 .
\tag{30.2}
$$

若 $\eta\ne0$，则 $k\le n$，而且 $L^r\eta$ 在 $0\le r\le n-k$ 时非零，在 $r=n-k+1$ 时变为零。

**证明。** 当 $r=1$，由于 $\Lambda\eta=0$，式 (30.1) 给系数 $n-k$。若对 $r-1$ 成立，用 $\Lambda L=L\Lambda+H$ 作用在 $L^{r-1}\eta$ 上，得到两个系数相加：

$$
(r-1)(n-k-r+2)+n-k-2(r-1)=r(n-k-r+1).
$$

对 $r=1$，伴随关系给 $\|L\eta\|^2=(n-k)\|\eta\|^2$，故 $k>n$ 不可能有非零本原形式。一般有

$$
\|L^r\eta\|^2=r(n-k-r+1)\|L^{r-1}\eta\|^2,
$$

所以在所述范围内由正系数保持非零，在最后一步因系数变为零而消失。

## 30.3 从本原串读出低次到高次的同构

**定理 30.3（线性 Lefschetz 分解）。** 在每个次数 $k$，

$$
\bigwedge\nolimits^k V^*=
\bigoplus_{\substack{r\ge0,\,k-2r\ge0\\r\le n-(k-2r)}} L^r P^{k-2r}.
\tag{30.3}
$$

此外对 $0\le k\le n$，$L^{n-k}:\bigwedge^k V^*\to\bigwedge^{2n-k}V^*$ 为同构，且 $P^k=\ker L^{n-k+1}$。

**证明。** 由伴随关系，$\bigwedge^kV^*=\ker\Lambda\oplus L(\bigwedge^{k-2}V^*)$；递推并删去命题 30.2 中超出串尾的项，得到 (30.3) 的张成。要看是直和，设两个项同为次数 $k$，分别是 $L^r\eta,L^s\theta$，其中 $r>s$。将右侧的 $L^s$ 转为左侧的 $\Lambda^s$，用 (30.2) 得内积为某个常数乘 $\langle L^{r-s}\eta,\theta\rangle=0$，因为 $\theta$ 本原而 $r-s>0$。所以各不同起始次数的分量正交。

在次数 $k$ 的 $L^rP^{k-2r}$ 上，再上升 $n-k$ 次，得到 $L^{n-k+r}P^{k-2r}$，仍处在同一条串的非零范围内。次数 $2n-k$ 的任一成分 $L^s P^{2n-k-2s}$ 由非零范围 $s\le n-(2n-k-2s)$ 推出 $s\ge n-k$，故恰从 $r=s-(n-k)$ 得到。于是 $L^{n-k}$ 在两次数间一一对应。若再多上一层，本原项 $r=0$ 被杀掉，而所有 $r\ge1$ 的项仍未超过各自串尾且不互相抵消。因此核正是 $P^k$。

这份同构只在每个切空间的外代数中成立。对辛流形，虽然 $d\omega=0$ 让楔乘下降到 de Rham 上同调，却不能从逐点同构直接推出全局上同调同构。

## 习题

[查看本章题解](SOLUTIONS.md#第三十章)

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 在四维辛向量空间，对 $1,x_1,x_1\wedge y_1,x_1\wedge y_1\wedge x_2$ 分别求 $H$ 的作用，用每对的占用数核对。

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 在四维空间解释一个二形式本原当且仅当它与 $\omega$ 的楔积为零。检查 $x_1\wedge y_1-x_2\wedge y_2$ 与 $x_1\wedge x_2$。

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3。** 在六维，取单位单形式 $\eta$。求 $\Lambda L\eta,\Lambda L^2\eta,L^3\eta$，以及 $L\eta,L^2\eta$ 的范数平方。

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4。** 对 $k\le n$ 计算 $\dim P^k$。给出六维中本原二形式和本原三形式的维数。

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5。** 六维中给二形式 $\beta=x_1\wedge x_2+a\omega$。求 $\beta$ 本原的充要条件，并从本原判据直接算出 $L^2\beta$。

</div>
