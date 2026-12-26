# 第二章　一张超有限网格怎样恢复 Lebesgue 测度

即使每张网格只有有限多个点，超有限网格上仍有足够多的事件，可以记录一个点所接近的实数。给定阈值 $t$，先在每张有限网格里数坐标小于 $t$ 的点，再处理靠得任意近的那些阈值，便可读出标准实数的分布。这里的可数并可能超出内部集合代数，需要先获得 Loeb 测度。构造完成后，同一办法也能把有界函数的网格平均写成积分。

## 2.1 从代数上的概率到完备概率空间

继续使用[第一章](01_internal_sets_and_counting_premeasure.md)中的有限集合族 $(X_n)$、超有限集合 $X$、内部代数 $\mathcal A$ 和计数前测度 $p_0$。由有限前测度的 Carathéodory 扩张定理，$p_0$ 在 $\sigma(\mathcal A)$ 上有唯一的概率测度扩张。把零测集合的任意子集纳入可测集，得到完备概率空间 $(X,\mathcal L,p)$。这里的 $\mathcal L$ 是该扩张的完备化，$p$ 称为 **Loeb 概率测度**。特别地，对任意内部集合 $A$ 有 $p(A)=p_0(A)$。

对一个事后生成的 Loeb 可测集合，仍可以从内部集合读出任意精度的概率。

**引理 2.1（以内部集合近似）。** 若 $E\in\mathcal L$，则对每个 $\varepsilon>0$ 存在 $A\in\mathcal A$，使 $p(E\triangle A)<\varepsilon$。

**证明。** 先在 $\sigma(\mathcal A)$ 中考虑具有该近似性质的集合族。它包含 $\mathcal A$，对补封闭，因为 $(X\setminus E)\triangle(X\setminus A)=E\triangle A$。对有限并也封闭，因为并集的近似误差集合包含在各单项误差集合的并中，故其概率不超过误差之和。对具有该性质的 $E_1,E_2,\ldots$，令 $E=\bigcup_{j\ge1}E_j$。由 $p(X)=1$ 和测度从下连续性，可取 $m$ 使 $p(E\setminus\bigcup_{j=1}^m E_j)<\varepsilon/2$。再用一个内部集合把有限并近似到 $\varepsilon/2$ 内，就得到 $E$ 的所需近似。于是该族是包含 $\mathcal A$ 的 $\sigma$ 代数，覆盖 $\sigma(\mathcal A)$。每个完备化中的集合与某个 $\sigma(\mathcal A)$ 集合只差一个零测集的子集，故也有同样近似。$\square$

**推论 2.2（网格无限变细时的无原子性）。** 若 $\lim_{\mathcal U}1/|X_n|=0$，则 Loeb 概率无原子。具体地，每个满足 $p(E)>0$ 的 $E\in\mathcal L$ 都有可测子集 $F\subset E$ 使 $0<p(F)<p(E)$。

**证明。** 取 $A=[A_n]\in\mathcal A$ 使 $p(E\triangle A)<p(E)/8$。每张网格从 $A_n$ 中选 $\lfloor|A_n|/2\rfloor$ 个点作为 $B_n$，令 $B=[B_n]\subseteq A$。由于分数 $|B_n|/|X_n|$ 与 $|A_n|/(2|X_n|)$ 的差绝对值不超过 $1/|X_n|$，有 $p(B)=p(A)/2$。令 $F=E\cap B$，则

$$
p(B)-p(E\triangle A)\le p(F)\le p(B).
$$

又 $|p(A)-p(E)|<p(E)/8$，代入上下界即得 $0<p(F)<p(E)$。$\square$

## 2.2 从网格点读出标准坐标

以下取 $X_n=\{0,\ldots,n-1\}$。对 $x=[k_n]\in X$，定义**标准部分映射**

$$
\pi(x)=\lim_{\mathcal U}\frac{k_n}{n}\in[0,1].
$$

坐标有界，且代表在大集上相等时坐标的超滤极限一致，所以 $\pi$ 定义良好。实数 $t\in[0,1]$ 可用 $k_n=\min(n-1,\lfloor nt\rfloor)$ 来逼近，误差至多 $1/n$，故 $\pi$ 是满射。它可以把多个不同的网格点送到同一个实数。

**定理 2.3（标准部分推前）。** $\pi$ 对 $[0,1]$ 的 Borel 集可测，且 $\pi_\#p$ 等于 $[0,1]$ 上的 Lebesgue 概率测度。对于 Lebesgue 可测集 $E\subseteq[0,1]$，也有 $\pi^{-1}(E)\in\mathcal L$ 与 $p(\pi^{-1}(E))=\lambda(E)$，其中 $\lambda$ 是完备的 Lebesgue 测度在 $[0,1]$ 上的限制。

**证明。** 对每个 $t\in\mathbb R$，置

$$
E_t=[\{k\in X_n:k/n<t\}].
$$

若 $0<t<1$，则在第 $n$ 张网格中满足 $k/n<t$ 的点数恰为 $\lceil nt\rceil$，故 $p(E_t)=t$。若 $t\le0$，则为零。若 $t\ge1$，则为一。在 $t=1$ 时每张网格也确实包含在条件 $k/n<1$ 下。

对每个实数 $t$，有

$$
\{x:\pi(x)<t\}=\bigcup_{m\ge1}E_{t-1/m}.
$$

若 $x$ 属于右侧某一内部事件，则 $k_n/n<t-1/m$ 在大集上成立，故其超滤极限至多 $t-1/m<t$。反过来，若 $\pi(x)<t$，选 $m$ 足够大使 $\pi(x)<t-1/m$。由超滤极限定义，坐标落在该阈值以下的指标集合是大集，因此 $x\in E_{t-1/m}$。这证明了等式。它说明 $\pi$ 可测，因为这样的阈值区间生成实数的 Borel $\sigma$ 代数。右侧递增，故

$$
p(\{\pi<t\})=\max(0,\min(t,1)).
$$

这与 $[0,1]$ 上 Lebesgue 测度的半轴读数相同。两份概率因而在 $[0,1]$ 内半开区间及端点生成的集合代数上相同，再由该代数上的有限扩张唯一性，在 Borel 集上相同。对 Lebesgue 可测 $E$，可取 Borel 集 $B$ 和 Borel 零测集 $N$ 使 $E\triangle B\subseteq N$。$\pi^{-1}(N)$ 是 Loeb 零测集，由完备性知 $\pi^{-1}(E)$ 可测且与 $\pi^{-1}(B)$ 等测度。$\square$

例如，$p(\{\pi=1\})=0$，因为 $p(\{\pi<1\})=1$，且 $\pi$ 的值域包含在 $[0,1]$ 中。这个零测纤维仍有点，零概率与空集合在这里有明确区别。

## 2.3 有界网格平均与 Loeb 积分

在任意非空有限集合族 $(X_n)$ 中，给定实值函数 $f_n:X_n\to\mathbb R$，并设存在 $M<\infty$ 使对每个 $n\ge1$ 和 $k\in X_n$ 有 $|f_n(k)|\le M$。可将其在超有限集合上的实数读数写为

$$
F([k_n])=\lim_{\mathcal U} f_n(k_n).
$$

若两个序列代表同一点，它们给出的函数值在大集上相同，故 $F$ 定义良好。

**定理 2.4（统一有界的平均公式）。** 函数 $F$ 在 Loeb 概率空间上可测，且

$$
\int_XF\,dp=\lim_{\mathcal U}\frac{1}{|X_n|}\sum_{k\in X_n} f_n(k).
$$

**证明。** 可测性直接来自

$$
\{F<t\}=\bigcup_{m\ge1}[\{k\in X_n:f_n(k)<t-1/m\}],
$$

等式的两边由超滤极限的邻域条件互相包含，理由与标准坐标相同。为证明积分式，固定正整数 $m$ 并令 $g_{m,n}(k)=\lfloor m f_n(k)\rfloor/m$。每个 $g_{m,n}$ 取值于同一有限格点族，误差 $|f_n-g_{m,n}|\le1/m$。对其中一个格点值 $c$，事件 $B_c=[\{k:g_{m,n}(k)=c\}]$ 为内部集合。各 $B_c$ 分割 $X$，因为任意代表序列上的有限值分割恰有一个取值的指标集为大集。于是在 $B_c$ 上，$g_{m,n}$ 的超滤极限 $G_m$ 为 $c$。按有限值求积分，得到

$$
\int_XG_m\,dp=\sum_c c\,p(B_c)
=\lim_{\mathcal U}\frac{1}{|X_n|}\sum_{k\in X_n}g_{m,n}(k).
$$

其中第二步把 $p(B_c)$ 写成相应网格比例的超滤极限，再交换有限和。由于 $|F-G_m|\le1/m$，两份积分相差至多 $1/m$。每张网格上的两份平均也相差至多 $1/m$，所以两份平均的超滤极限同样满足这个误差界。令 $m\to\infty$ 即得公式。$\square$

对于均匀网格上的 $f_n(k)=(k/n)^2$，超滤极限与连续函数 $t\mapsto t^2$ 相容，故 $F=\pi^2$。网格平均为 $(n-1)n(2n-1)/(6n^3)$，其极限是 $1/3$。推前定理也给出 $\int_X\pi^2\,dp=\int_0^1t^2\,dt=1/3$。这里前者用有限求和，后者用连续实区间的测度。

## 习题

<div data-mb-exercise="loeb-02-nonempty-null-fiber">

**2.1　同一个标准读数。** 对均匀网格，证明任意 $t\in[0,1]$ 的纤维 $\pi^{-1}(\{t\})$ 是非空的 Loeb 零测集。再为 $t=1/2$ 构造两个不同的网格点，它们的标准坐标都等于 $1/2$。

</div>

<div data-mb-exercise="loeb-02-proportional-subsets">

**2.2　从内部集合中取固定比例。** 若 $1/|X_n|$ 的超滤极限为零，对任意内部集合 $A$ 和 $\theta\in[0,1]$，构造内部子集 $B\subseteq A$ 使 $p(B)=\theta p(A)$。

</div>

<div data-mb-exercise="loeb-02-even-grid-pushforward">

**2.3　只保留偶数网格点。** 对均匀网格，令 $A=[\{k\in X_n:k\text{ 为偶数}\}]$，并在 $X$ 上定义概率 $p_A(E)=2p(E\cap A)$。证明 $\pi_\#p_A$ 仍是 $[0,1]$ 上的 Lebesgue 概率测度。

</div>

<div data-mb-exercise="loeb-02-average-and-pushforward">

**2.4　两种方法求同一个平均。** 取 $f_n(k)=(k/n)(1-k/n)$。分别通过有限求和与标准部分推前计算 $\int_XF\,dp$。

</div>

<div data-mb-exercise="loeb-02-unbounded-spikes">

**2.5　只放在一个网格点上的尖峰。** 令 $f_n(k)=n\mathbf 1_{\{0\}}(k)$。证明网格平均恒为一。再说明逐点的扩展超滤读数在 $[0]$ 上为 $+\infty$、在其余点为零，并计算该扩展函数的 Loeb 积分。这说明为什么不能从几乎处处有限直接去掉定理 2.4 的统一有界假设。

</div>
