# 第二十一章　相同质量幂次的点，合起来究竟有多大

偏置分配把同一个 Cantor 集分成许多类：有的点周围质量衰减快，有的点周围衰减慢。但要比较两类点在几何上谁更大，挑一个点计算并不够，还要问需要多少个小区间才能把一整类盖住。我们先数位数相同、零的比例相近的地址，再用专为目标频率选择的概率测度给出相反方向的估计。最后对照上一章的整层质量和，看看不同算法是否给出同一个维数。

## 21.1 数出某个频率的候选区间

仍用上一章的三分 Cantor 集 $C$。固定 $0\le\theta\le1$，记
$$
 E_\theta=\{x\in C : k_n(x)/n\longrightarrow\theta\}.
$$
这是 Borel 集，因为每个有限位频率只取有限多个值，它的水平集是有限柱集的并。写 $\mathcal H^s$ 为通过任意小直径覆盖定义的 $s$ 维 Hausdorff 测度，$\dim_H$ 为使该测度降为零的临界指数。

**引理 21.1（精确频率的计数上界）。** 对 $0\le k\le n$，
$$
 \binom nk\le \exp(nH(k/n)).
 \tag{21.1}
$$

**证明。** 令 $u=k/n$。若 $0<u<1$，把它当成每位出现零的概率，则二项分布在 $k$ 处的概率
$$
 \binom nk u^k(1-u)^{n-k}
$$
不超过 $1$。除以两项幂的乘积即得 (21.1)。若 $k=0$ 或 $n$，只有一个字，右端也等于 $1$。

**定理 21.2（频率集合的维数）。** 对所有 $0\le\theta\le1$，
$$
 \dim_H E_\theta=\frac{H(\theta)}{\log3}.
 \tag{21.2}
$$

**证明。** 先证上界。取 $\delta>0$，令 $J_\delta=[\theta-\delta,\theta+\delta]\cap[0,1]$，并记 $h_\delta=\max_{u\in J_\delta}H(u)$。对于任意整数 $N$，只看从第 $N$ 位长度开始，每个前缀的零频率都在 $J_\delta$ 的那些地址。在每个 $n\ge N$，可以用满足频率条件的第 $n$ 层区间覆盖这些点。由 (21.1)，这些区间不多于 $(n+1)e^{nh_\delta}$ 个，每个直径 $3^{-n}$。如果 $s>h_\delta/\log3$，覆盖代价不超过
$$
 (n+1)e^{n(h_\delta-s\log3)}\longrightarrow0.
$$
于是该部分集合的 $\mathcal H^s$ 为零。$E_\theta$ 包含于这些集合关于 $N$ 的可数并，结论对整个 $E_\theta$ 有效。让 $\delta\downarrow0$，由熵的连续性得到上界。

再证下界。若 $\theta=0$ 或 $1$，全二或全零的地址已经证明相应集合非空，上界就是零。设 $0<\theta<1$，用参数为 $\theta$ 的测度 $\nu=\mu_\theta$。强大数律给 $\nu(E_\theta)=1$，上一章证明在 $E_\theta$ 的每一点都有 $d_\nu(x)=d=H(\theta)/\log3$。固定 $0<s<d$，取
$$
 F_m=\{x\in E_\theta : \nu(B(x,r))\le r^s
          \ \text{for all }r\in\mathbb Q\cap(0,1/m)\}.
$$
这些集合可测：对固定 $r$，球质量是分布函数在 $x+r$ 与 $x-r$ 处的差，分布函数因测度无原子而连续。由球的单调性和从上方逼近，$F_m$ 上的不等式也适用于任意实数 $0<r<1/m$。由于每点的局部维数是 $d>s$，且 $\log r<0$，每点都属于某个 $F_m$。因此至少有一个 $m$ 使 $\nu(F_m)>0$。

用一族直径小于 $1/(2m)$ 的集合 $U_i$ 覆盖 $F_m$。忽略不与 $F_m$ 相交的集合。若 $U_i$ 的直径 $d_i$ 正，选 $x_i\in U_i\cap F_m$，则 $U_i$ 包含于 $B(x_i,2d_i)$。零直径集合至多包含一个点，贡献的质量为零。由测度的次可加性得到覆盖代价的统一下界
$$
 \nu(F_m)\le\sum_{i:d_i>0}\nu(B(x_i,2d_i))
              \le 2^s\sum_i d_i^s.
$$
所以 $\mathcal H^s(F_m)>0$，$\dim_H E_\theta\ge s$；令 $s\uparrow d$ 即得 (21.2)。

这个证明的两边来自不同信息：上界只需要知道每层可能有多少个字，下界则用新测度保证这些地址不是只在有限长度时看起来多。不能只数单层的字，就断言无限频率集合的下界。

## 21.2 支集与全质量集合不是一回事

**推论 21.3（两个维数）。** $\dim_H C=\log2/\log3$。对每个 $0<p<1$，
$$
 \inf_{\substack{A\subseteq C,\ A\text{ Borel}\\ \mu_p(A)=1}}\dim_H A
       =\frac{H(p)}{\log3}.
 \tag{21.3}
$$
当 $p\ne1/2$ 时，右端严格小于 $\dim_H C$。

**证明。** 用全部 $2^n$ 个第 $n$ 层区间覆盖 $C$，给出 $\dim_H C\le\log2/\log3$；$E_{1/2}\subseteq C$ 与 (21.2) 给出相反方向。强大数律使 $E_p$ 成为全质量集，故 (21.3) 的左端至多为 $H(p)/\log3$。对任意全质量 Borel 集 $A$，在定理 21.2 的下界证明中取 $\theta=p$，把 $F_m$ 改为 $F_m\cap A$，仍保留同样的正质量与覆盖界，于是 $\dim_H A\ge H(p)/\log3$。最后，$H$ 在 $(0,1)$ 上满足 $H'(p)=\log((1-p)/p)$、$H''(p)=-1/[p(1-p)]$，唯一极大点是 $1/2$。

## 21.3 从整层质量和读出局部维数谱

现在指定原测度为带偏置的 $\mu_p$，即 $p\ne1/2$。把哪些点有局部维数 $\alpha$ 记作
$$
 L_p(\alpha)=\{x\in C:d_{\mu_p}(x)=\alpha\}.
$$
定理 20.2 说明，$\alpha$ 若在 $a_p([0,1])$ 内，有唯一的 $\theta\in[0,1]$ 使 $\alpha=a_p(\theta)$，且 $L_p(\alpha)=E_\theta$。我们可以将 (21.2) 改写成从分配函数 $\tau_p$ 得到的 Legendre 形式。

**定理 21.4（局部维数谱的极值公式）。** 若 $p\ne1/2$，则对 $0\le\theta\le1$，
$$
 \dim_H L_p(a_p(\theta))
       =\inf_{q\in\mathbb R}\{q\,a_p(\theta)-\tau_p(q)\}
       =\frac{H(\theta)}{\log3}.
 \tag{21.4}
$$
当 $0<\theta<1$ 时，极小值在唯一满足 $p_q=\theta$ 的 $q$ 处取得；当 $\theta=0$ 或 $1$，可沿 $p_q$ 趋向该端点取下确界。

**证明。** 定义
$$
 D(\theta\|u)=\theta\log\frac{\theta}{u}
         +(1-\theta)\log\frac{1-\theta}{1-u},\qquad 0<u<1,
$$
继续采用 $0\log0=0$ 的约定。由 $\log z\le z-1$（$z>0$）应用于 $u/\theta$ 与 $(1-u)/(1-\theta)$，得到 $D(\theta\|u)\ge0$，等号要求 $u=\theta$；当 $\theta$ 是端点，直接计算得到同样的非负结论。代入 $p_q=p^q/(p^q+(1-p)^q)$，有
$$
 \begin{aligned}
 q\,a_p(\theta)-\tau_p(q)
    &=\frac{-\theta\log p_q-(1-\theta)\log(1-p_q)}{\log3}\\
    &=\frac{H(\theta)+D(\theta\|p_q)}{\log3}.
 \end{aligned}
$$
$p\ne1/2$ 时，$\log(p_q/(1-p_q))=q\log(p/(1-p))$ 是斜率非零的直线，所以 $p_q$ 恰好遍历 $(0,1)$。内部点令 $p_q=\theta$ 便达下界；端点可使 $D$ 趋零。再与 $L_p(a_p(\theta))=E_\theta$、定理 21.2 合并即可。

不带偏置时，$\tau_{1/2}(q)=(q-1)\log2/\log3$。这时并非所有频率集合的维数变得一样，而是局部维数不再区分它们：$L_{1/2}(\log2/\log3)=C$，其他 $\alpha$ 的水平集为空。偏置情形的可达区间外也没有点；不可把形式极值在可达区间外取到的 $-\infty$ 当作非空集合的 Hausdorff 维数。

## 21.4 习题

<div data-mb-exercise="ch21-ex01">

**21.1** 证明 $E_{1/2}$ 与整个 $C$ 的 Hausdorff 维数相同，但只要 $p\ne1/2$，就有 $\mu_p(E_{1/2})=0$。为什么两个结论不矛盾？

</div>

<div data-mb-exercise="ch21-ex02">

**21.2** 取 $p=1/4$、$\theta=1/10$。确定 (21.4) 右边极小值所对应的 $q$，并直接化简 $q\,a_p(\theta)-\tau_p(q)$，写成 $H(1/10)/\log3$。

</div>

<div data-mb-exercise="ch21-ex03">

**21.3** 虽然 $\dim_HE_0=0$，证明 $E_0$ 不可数。可以只让下标是二的幂的位自由取值。

</div>

<div data-mb-exercise="ch21-ex04">

**21.4** 对 $p=1/4$ 精确求全质量 Borel 集所能达到的最小 Hausdorff 维数，以及与 $\dim_H C$ 的差。把同一个比较对 $p=1/2$ 做一遍。

</div>

<div data-mb-exercise="ch21-ex05">

**21.5** 固定一个有限前缀 $w$。证明 $E_\theta\cap C_w$ 与 $E_\theta$ 的 Hausdorff 维数相同，对 $\theta=0,1$ 也成立。不要用测度的几乎处处结论代替对集合的论证。

</div>

[查看习题解答](SOLUTIONS.md#第二十一章)
