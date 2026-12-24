# 第二十七章　同样多的格子，集中在少数列里为何改变 Hausdorff 维数

用同一大小的方块扫一遍地毯，数出来的盒维数只看列数和总格数。Hausdorff 覆盖可以在不同地方停在不同尺度，单看总数不再够用。格子多的列当然要分到更多质量，却不该按格数直接分；横、竖方向读的位数不同，正好决定该把格数提到什么幂。

**先修。** [近正方形与序列超度量](26_bedford_mcmullen_approximate_squares_and_box_dimension.md)、质量分布法与独立同分布强大数定律。沿用 $m,n,C,N_i,\alpha,\ell(k),Q_k$ 的记号。

## 27.1　选一种让两层平均正好抵消的质量

令

$$
Z=\sum_{i\in C}N_i^\alpha,\qquad
s_*=\frac{\log Z}{\log m},\qquad
p_i=\frac{N_i^\alpha}{Z}.
$$

每一步独立按 $p_i$ 选列，再在该列的 $N_i$ 个格中等概率选一行，得到 Bernoulli 测度 $\mu$。设 $S_k=\sum_{j=1}^k\log N_{i_j}$。近正方形固定前 $k$ 个列号，只固定前 $\ell(k)$ 个行号，因此

$$
\log\mu(Q_k)=-k\log Z+\alpha S_k-S_{\ell(k)}. \tag{27.1}
$$

典型序列的 $S_k/k$ 和 $S_{\ell(k)}/\ell(k)$ 都趋于同一列平均。由于 $\ell(k)/k\to\alpha$，(27.1) 给出几乎处处的局部质量指数

$$
\frac{\log \mu(Q_k)}{\log m^{-k}}\longrightarrow s_*.
$$

于是 $\dim_{\rm H}\Sigma\ge s_*$。具体地，若 $s_*>0$，取 $0<\epsilon<s_*$；有一个正质量的子集，其上对所有足够大的 $k$ 一致有 $\mu(Q_k)\le m^{-k(s_*-\epsilon)}$。因为几乎每点从某个级别起就满足这组条件，可按这个起始级别取可数并，选到一个正质量的部分。把 $\mu$ 限制并归一到该部分，任何和它相交的小球都可以用相交点作为中心，再用上述柱集估计；质量分布法给出维数下界 $s_*-\epsilon$。最后令 $\epsilon\downarrow0$。$s_*=0$ 时下界自动成立。

## 27.2　对任何序列，都能等到一个适合覆盖的尺度

强大数定律不能控制每一条序列。但下面的较弱事实已经够用。设 $a_j=\log N_{i_j}$、$A_k=S_k/k$，这是有界实数序列。总有

$$
\limsup_{k\to\infty}\bigl(A_k-A_{\ell(k)}\bigr)\ge0. \tag{27.2}
$$

否则有 $\eta>0$，对所有足够大的 $k$ 都有 $A_k\le A_{\ell(k)}-\eta$。给定任意有限步数 $J$，从足够大的 $k$ 开始反复取 $\ell(k)=\lfloor\alpha k\rfloor$，可以让前 $J$ 步的索引都仍足够大；逐次使用不等式，便得最初的平均至少比最后的少 $J\eta$，违反平均的统一上下界。

又因为 $S_\ell/k=(\ell/k)A_\ell$，把 (27.2) 代入 (27.1) 可知：给定 $\epsilon>0$，对每条序列，总有任意大的 $k$ 满足

$$
\mu(Q_k)\ge m^{-k(s_*+\epsilon)}.
$$

从级别 $L$ 起，对每条序列在第一次满足此条件时停下。得到的不同柱集互不相交：若一只严格包含另一只，后者的序列已该在前者停下。它们覆盖所有序列，且总质量至多一。因此在指数 $s_*+2\epsilon$ 下的代价满足

$$
\sum_{Q_k\text{ 为停止柱}}(\operatorname{diam}Q_k)^{s_*+2\epsilon}
\le m^{-L\epsilon}\sum_{Q_k\text{ 为停止柱}}\mu(Q_k)
\le m^{-L\epsilon}.
$$

令 $L\to\infty$ 得 $\dim_{\rm H}\Sigma\le s_*+2\epsilon$，再令 $\epsilon\downarrow0$ 并用编码维数等式，便有

$$
\boxed{\dim_{\rm H}K=\frac{\log\!\left(\sum_{i\in C}N_i^\alpha\right)}{\log m}.} \tag{27.3}
$$

这里下界只用典型序列，上界则为每条序列选自己的停点。把第二步错误地替换为「所有序列同时满足强大数定律」，会遗漏维数可能不可忽略的例外集。

## 27.3　熵的解释：列在每一层都计入，行只有一部分

若改用任意列概率 $q_i$ 和列内行分布 $r_i$，两段前缀分别贡献列熵与加权行熵。设 $H(q)=-\sum_i q_i\log q_i$（零项记为零），对该乘积测度的典型柱集仍由强大数定律得到指数

$$
\frac{H(q)+\alpha\sum_i q_i H(r_i)}{\log m}.
$$

行熵至多是 $\log N_i$，由等概率行达到。此时分子的最大化简化为

$$
H(q)+\alpha\sum_i q_i\log N_i
=\log Z-\sum_i q_i\log(q_i/p_i)\le\log Z.
$$

末项非负可由 $\log x\le x-1$ 对 $x=p_i/q_i$ 得到；等号恰在 $q=p$。这个计算说明为什么选择 $p_i$，而上节的停止证明才说明没有被某种更复杂的非乘积选法漏掉的更大维数。

最后由 $x^\alpha$ 的严格凹性，

$$
Z\le M(N/M)^\alpha,
$$

等号恰在所有非空列有相同格数时成立。因此一般有 $\dim_{\rm H}K\le\dim_{\rm B}K$，列内格数不均便严格小于。上章 $m=3,n=9$ 的 $1,4$ 两列有 $Z=1+2=3$，Hausdorff 维数恰为 $1$，却需要略高于一维的等尺度盒数。

## 习题

[查看本章题解](SOLUTIONS.md#第二十七章)

<div data-mb-exercise="ch27-ex01">

**练习 27.1。** 对 $m=3,n=9$、格数 $1,4$ 两列，求最优列权、每格权和两种维数。格数为 $4$ 的列是否得到总质量的 $4/5$？

</div>

<div data-mb-exercise="ch27-ex02">

**练习 27.2。** 若 $M$ 列各有 $r$ 个格，证明所有级别 $k$ 柱集的质量统一与 $m^{-ks_*}$ 相差常数倍。在序列超度量上证明 $0<\mathcal H^{s_*}(\Sigma)<\infty$（假设 $s_*>0$）。

</div>

<div data-mb-exercise="ch27-ex03">

**练习 27.3。** 取 $m=2,n=4$，两列分别有 $1,4$ 个格。若五个格等概率，求典型柱集的质量指数，并证明它严格小于 (27.3) 的最优值。

</div>

<div data-mb-exercise="ch27-ex04">

**练习 27.4。** 为何 (27.2) 不能把 $\limsup$ 换作 $\liminf$？取 $\alpha=1/2$、$a_1=0$，令 $a_j=1$ 当 $2^{2r}<j\le2^{2r+1}$（$r\ge0$），其他位置 $a_j=0$。沿 $k=2^{2r+1}$ 和 $k=2^{2r+2}$ 计算两个极限。

</div>

<div data-mb-exercise="ch27-ex05">

**练习 27.5。** 在 $m=3,n=9$ 的两列里比较格数 $(1,5)$ 与 $(3,3)$。证明盒维数相同，但后者的 Hausdorff 维数更高。

</div>
