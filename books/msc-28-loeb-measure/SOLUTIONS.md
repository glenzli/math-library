# 习题解答

## 第一章　有限网格的计数怎样跨过可数分割

<div data-mb-solution="loeb-01-two-ultrafilters-answer" data-mb-for="loeb-01-two-ultrafilters">

**1.1** 记 $D$、$D^c$ 分别为偶数集和奇数集。在余有限滤子中添入 $D$ 后，任一有限交仍非空，因为无限集 $D$ 与任意余有限集相交。它们生成真滤子，再沿第一章的极大滤子构造，可扩张为含 $D$ 的自由超滤 $\mathcal U_0$。同理，利用 $D^c$ 得到自由超滤 $\mathcal U_1$。在 $\mathcal U_0$ 的大集 $D$ 上，$r_n$ 恒为 $0$，所以 $\lim_{\mathcal U_0}r_n=0$。在 $\mathcal U_1$ 的大集 $D^c$ 上，$r_n$ 恒为 $1$，因此 $\lim_{\mathcal U_1}r_n=1$。

</div>

<div data-mb-solution="loeb-01-counting-intersections-answer" data-mb-for="loeb-01-counting-intersections">

**1.2** 令 $m_n=\lceil n/2\rceil$，则 $A_n=\{0,\ldots,m_n-1\}$，故 $p_0([A_n])=\lim_{\mathcal U}m_n/n=1/2$。$B_n$ 的点数同样为 $\lceil n/2\rceil$，概率也是 $1/2$。交集由 $A_n$ 中的偶数点组成，其点数为 $\lceil m_n/2\rceil$。因为 $m_n/n\to1/2$，故 $\lceil m_n/2\rceil/n\to1/4$。内部集合的交并运算与逐网格运算相容，再用有限容斥得

$$
p_0([A_n]\cap[B_n])=\tfrac14,\qquad
p_0([A_n]\cup[B_n])=\tfrac12+\tfrac12-\tfrac14=\tfrac34.
$$

</div>

<div data-mb-solution="loeb-01-bounded-fiber-size-answer" data-mb-for="loeb-01-bounded-fiber-size">

**1.3** 集合 $D_j=\{n:|X_n|=j\}$（$1\le j\le M$）彼此不交，其有限并是大集。如果没有任何一个 $D_j$ 属于 $\mathcal U$，则所有 $D_j^c$ 属于 $\mathcal U$，它们的交也属于 $\mathcal U$，与并集为大集矛盾。两个不交的大集不可同时出现，故有唯一的 $D_m$ 为大集。

在 $D_m$ 的各指标，将 $X_n$ 枚举为 $x_n^1,\ldots,x_n^m$，在 $D_m$ 外用任意点补足这些序列。它们给出 $m$ 个不同的类，因为两份不同枚举位置在整个 $D_m$ 上不同。任取 $[y_n]\in X$，$D_m$ 由各集合 $\{n\in D_m:y_n=x_n^j\}$ 分成 $m$ 片，故某一片为大集，$[y_n]$ 就是相应枚举序列的类。每个单点由一列单点表示，在 $D_m$ 上其逐网格概率恒为 $1/m$，所以内部概率为 $1/m$。

</div>

<div data-mb-solution="loeb-01-unbounded-grid-index-answer" data-mb-for="loeb-01-unbounded-grid-index">

**1.4** 对固定 $m\ge1$，$n>m$ 时事件点数为 $n-m$，故概率比例趋于一，即 $p_0(A^m)=1$。序列 $k_n=n-1$ 在 $n\ge m+1$ 时满足 $k_n\ge m$，所以 $[n-1]$ 属于每一个 $A^m$。对固定 $k\ge0$，其最终常值点可由序列 $\min(k,n-1)$ 表示。取 $m=k+1$，各指标上的坐标均小于 $m$，该点不在 $A^{k+1}$ 中，因此也不在交内。

</div>

<div data-mb-solution="loeb-01-external-countable-union-answer" data-mb-for="loeb-01-external-countable-union">

**1.5** 对 $k\ne j$，当 $n>\max(k,j)$ 时代表分别等于 $k$ 和 $j$，故 $x^k\ne x^j$。每个 $\{x^k\}$ 等于 $[\{\min(k,n-1)\}]$，因而是内部集合。如果 $S$ 也是内部集合，那么它被这些单点可数覆盖，推论 1.2 给出一个有限子覆盖。这会使 $S$ 成为有限集，与这些点两两不同矛盾。因此 $S$ 在由内部集合生成的 $\sigma$ 代数中，却不在内部代数中。

</div>

## 第二章　一张超有限网格怎样恢复 Lebesgue 测度

<div data-mb-solution="loeb-02-nonempty-null-fiber-answer" data-mb-for="loeb-02-nonempty-null-fiber">

**2.1** 给定 $t\in[0,1]$，序列 $k_n=\min(n-1,\lfloor nt\rfloor)$ 满足 $|k_n/n-t|\le1/n$，故其类的标准坐标是 $t$。于是纤维非空。由定理 2.3，它是可测集且 $p(\pi^{-1}(\{t\}))=\lambda(\{t\})=0$。特别地，取 $x=[\lfloor n/2\rfloor]$、$y=[\min(n-1,\lfloor n/2\rfloor+1)]$，两个序列在所有 $n\ge4$ 上都相差一，因此 $x\ne y$。两者除以 $n$ 后都普通收敛到 $1/2$，故 $\pi(x)=\pi(y)=1/2$。

</div>

<div data-mb-solution="loeb-02-proportional-subsets-answer" data-mb-for="loeb-02-proportional-subsets">

**2.2** 写 $A=[A_n]$，逐指标选择 $B_n\subseteq A_n$ 使 $|B_n|=\lfloor\theta|A_n|\rfloor$，$A_n$ 为空时也可这样做。置 $B=[B_n]$，则 $B\subseteq A$。由

$$
0\le \theta\frac{|A_n|}{|X_n|}-\frac{|B_n|}{|X_n|}<\frac1{|X_n|}
$$

与 $\lim_{\mathcal U}1/|X_n|=0$ 可知 $p(B)=\theta p(A)$。该论证也包含 $\theta=0,1$，这时可直接取 $B=\varnothing$ 或 $B=A$。

</div>

<div data-mb-solution="loeb-02-even-grid-pushforward-answer" data-mb-for="loeb-02-even-grid-pushforward">

**2.3** $p(A)=1/2$，所以 $p_A(E)=2p(E\cap A)$ 的确是概率测度。沿用第二章的内部事件 $E_s=[\{k:k/n<s\}]$。对 $0<s<1$，$A\cap E_s$ 在每张网格上由 $0,1,\ldots,\lceil ns\rceil-1$ 中的偶数点构成。计数比例为 $\lceil\lceil ns\rceil/2\rceil/n$，普通收敛到 $s/2$。在 $s\le0$ 的情形该比例为零，在 $s\ge1$ 的情形其极限为 $1/2$。故

$$
p_A(E_s)=\max(0,\min(s,1)).
$$

对每个 $t$，用 $\{\pi<t\}=\bigcup_{m\ge1}E_{t-1/m}$ 与从下连续性，得 $p_A(\{\pi<t\})=\max(0,\min(t,1))$。由有限测度扩张唯一性，这一半轴读数确定 $\pi_\#p_A$ 为所求的 Lebesgue 概率测度。

</div>

<div data-mb-solution="loeb-02-average-and-pushforward-answer" data-mb-for="loeb-02-average-and-pushforward">

**2.4** 有限网格平均为

$$
\frac1n\sum_{k=0}^{n-1}\left(\frac{k}{n}-\frac{k^2}{n^2}\right)
=\frac{n-1}{2n}-\frac{(n-1)(2n-1)}{6n^2}=\frac{n^2-1}{6n^2}.
$$

由定理 2.4，积分等于上式的超滤极限 $1/6$。以推前方式计算时，$t\mapsto t(1-t)$ 在 $[0,1]$ 上连续，所以超滤极限的邻域条件给出 $F=\pi(1-\pi)$。再由定理 2.3，$\int_XF\,dp=\int_0^1t(1-t)\,dt=1/6$。

</div>

<div data-mb-solution="loeb-02-unbounded-spikes-answer" data-mb-for="loeb-02-unbounded-spikes">

**2.5** 每张网格只有 $k=0$ 时函数值为 $n$，平均恰为 $n/n=1$。在网格原点 $x^0=[0]$，对任何实数 $M>0$，函数值 $f_n(0)>M$ 的指标集余有限，故扩展超滤读数为 $+\infty$。对于 $[k_n]\ne x^0$，若 $\{n:k_n=0\}$ 为大集就会是同一个点，因此其补是大集。在该补上 $f_n(k_n)=0$，所以读数为零。

所得函数 $F$ 可测，因为单点 $\{x^0\}$ 是内部集合。对每个正整数 $m$，$F\wedge m=m\mathbf1_{\{x^0\}}$ 的积分为零，因为 $p(\{x^0\})=\lim_{\mathcal U}1/n=0$。由单调收敛，$\int_XF\,dp=0$。它几乎处处有限，然而网格平均保持为一，质量集中到了被取读数时的零测集合。

</div>
