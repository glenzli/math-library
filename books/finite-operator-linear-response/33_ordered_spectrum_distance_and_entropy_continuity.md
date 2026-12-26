# 第三十三章　迹距离很小时矩阵熵能差多少：有序谱的比较与最大耦合界

上一章证明矩阵相对熵可以控制迹距离，且这条不等式在秩亏态上也合法。相反的方向若比较自身熵 $S(\rho)$ 与 $S(\sigma)$，由于各自特征值在零附近的 $-x\log x$ 斜率无界，不能直接用普通 Lipschitz 常数作全局估计。本章从两个简单且独立的结构出发：有序特征值的总变差不超过矩阵迹距离；有限概率的熵差可由最大公共质量耦合控制。将两者结合得到可明确验证的有限维熵连续界，并给出达到该界的小距离例子。

## 33.1　有序特征值的全变差受迹距离控制

对两个 $d$ 维半正定迹一矩阵 $\rho,\sigma$，令 $r_1\ge\cdots\ge r_d$、$s_1\ge\cdots\ge s_d$ 分别为其按非增顺序排列的特征值。它们均是概率向量，记其全变差为
$$
 \delta_{\rm spec}=\frac12\sum_{i=1}^d|r_i-s_i| .
$$
它只比较谱概率，并未要求两个矩阵有同一特征基。

**引理 33.1（有序谱距离不超过迹距离）。**
$$
 \delta_{\rm spec}\le\delta:=\tfrac12\|\rho-\sigma\|_1.
 \tag{33.1}
$$

**证明。** 设 $X=\rho-\sigma=X_+-X_-$ 为正负谱部分分解。则 $\rho\preceq\sigma+X_+$。由 Hermitian 矩阵的 Courant–Fischer 极小极大原理，矩阵序 $A\preceq B$ 意味其按同样非增顺序的每个特征值 $\lambda_i(A)\le\lambda_i(B)$。故若 $t_i$ 为 $\sigma+X_+$ 的有序特征值，则对所有 $i$ 有 $r_i\le t_i,s_i\le t_i$。因此
$$
 \begin{aligned}
 \sum_{i:r_i>s_i}(r_i-s_i)
  &\le\sum_{i:r_i>s_i}(t_i-s_i)\\
  &\le\sum_i(t_i-s_i)
    =\operatorname{tr}X_+=\delta .
 \end{aligned}
$$
第二步使用各 $t_i-s_i\ge0$。因为 $r,s$ 的质量皆为一，左侧的正差总和恰等于其全变差 $\delta_{\rm spec}$，即得结论。证毕。

这个证明只需特征值逐序单调性和迹的加法性；不需要借用更强的双矩阵谱主序定理。如果两个矩阵共有特征基，而且排序后的特征值位置一致，则 $\delta_{\rm spec}=\delta$。反过来，矩阵迹距离还会包含特征方向的变化，相同的两个谱向量不能保证两个态相同。

## 33.2　有限概率的最大公共质量耦合

设 $p,q$ 是同一 $d$ 点集合上的概率向量（可以有零坐标）。令 $\varepsilon=\frac12\sum_i|p_i-q_i|$。给对角部分放入共同质量 $c_i=\min(p_i,q_i)$，则 $\sum_i c_i=1-\varepsilon$；剩余两组质量 $p_i-c_i,q_i-c_i$ 各自和为 $\varepsilon$，且其支撑相互不交。

**引理 33.2（精确的最大耦合）。** 存在联合随机变量 $(U,V)$，其边缘为 $p,q$，且
$$
 \mathbb P(U\ne V)=\varepsilon .
 \tag{33.2}
$$
任何具有这两个边缘的耦合，其不相等概率都至少为 $\varepsilon$。

**证明。** 任意耦合的对角质量 $\mathbb P(U=V=i)$ 不超过 $c_i$，所以总对角质量最多 $1-\varepsilon$，给必要下界。构造方面，若 $\varepsilon=0$，取全部共同质量放在对角线上即可。否则定义联合概率矩阵
$$
 \Gamma_{ij}=c_i\mathbf1_{\{i=j\}}
             +\frac{(p_i-c_i)(q_j-c_j)}{\varepsilon}.
$$
第二项全部非负，行和为 $p_i-c_i$、列和为 $q_j-c_j$，故 $\Gamma$ 边缘正确。由于对任一 $i$ 两个剩余因子至少一者为零，第二项不会增加任何对角质量。因此 $\mathbb P(U=V)=\sum_i c_i=1-\varepsilon$，得 (33.2)。证毕。

这一构造是有限概率空间中的普通耦合，不涉及矩阵态之间的联合实现。我们仅用它来比较谱概率的熵。

## 33.3　经典熵连续界及达到等号的分布

记 $H(p)=-\sum_i p_i\log p_i$，采用 $0\log0=0$。二元熵函数为
$$
 h(t)=-t\log t-(1-t)\log(1-t),\qquad0\le t\le1 .
$$

**定理 33.3（有限概率的熵差）。** 若 $d\ge2$，则
$$
 |H(p)-H(q)|\le h(\varepsilon)+\varepsilon\log(d-1).
 \tag{33.3}
$$
对某些概率对，该界可取等。

**证明。** 选引理33.2的耦合 $(U,V)$，记 $E=\mathbf1_{\{U\ne V\}}$，故 $E$ 为参数 $\varepsilon$ 的 Bernoulli 变量。有限概率熵的链式法则给
$$
 H(U|V)=H(E|V)+H(U|E,V).
$$
这里 $E$ 由 $U,V$ 确定，因而 $H(E|U,V)=0$。关于第一项，二元熵的凹性及 Jensen 不等式给 $H(E|V)\le H(E)=h(\varepsilon)$。关于第二项，当 $E=0$ 时，给定 $V$ 后 $U=V$ 完全确定，条件熵为零；当 $E=1$ 时，给定 $V$ 后 $U$ 只可能取其它至多 $d-1$ 个值，其熵不超过 $\log(d-1)$（由最大熵为均匀分布，或相对均匀概率的相对熵非负）。于是
$$
 H(U|V)\le h(\varepsilon)+\varepsilon\log(d-1).
$$
对称地，同一界也适用于 $H(V|U)$。而链式法则还给
$H(U)-H(V)=H(U|V)-H(V|U)$，两边的条件熵均非负，故绝对差不超过它们共同的上界，得到 (33.3)。

若取 $p=(1,0,\ldots,0)$、
$q=(1-\varepsilon,\varepsilon/(d-1),\ldots,\varepsilon/(d-1))$，
全变差恰为 $\varepsilon$、$H(p)=0$，而直接计算 $H(q)=h(\varepsilon)+\varepsilon\log(d-1)$。因此对每个 $\varepsilon\in[0,1]$ 该经典概率界都可取等。证毕。

当 $d=2$ 时，最后的 $\log(d-1)$ 为零；当 $d=1$ 时所有分布相同，熵差本来就是零，不必写含 $\log0$ 的表达式。

## 33.4　有限维矩阵态的熵连续性证书

矩阵态的熵 $S(\rho)=-\operatorname{tr}\rho\log\rho$ 依谱定义为 $H(r)$。由定理33.3可直接得到
$$
 |S(\rho)-S(\sigma)|
 \le h(\delta_{\rm spec})+\delta_{\rm spec}\log(d-1).
 \tag{33.4}
$$
要将这个谱距离换成输入可测量的迹距离，必须考虑右侧函数并非在整个 $[0,1]$ 上递增。

**定理 33.4（有限维迹距离熵连续界）。** 对 $d\ge2$ 的矩阵态，定义
$$
 \omega_d(\delta)=
 \begin{cases}
 h(\delta)+\delta\log(d-1),&0\le\delta\le1-1/d,\\
 \log d,&1-1/d<\delta\le1.
 \end{cases}
 \tag{33.5}
$$
则
$$
 |S(\rho)-S(\sigma)|\le\omega_d(\delta),\qquad
 \delta=\tfrac12\|\rho-\sigma\|_1.
 \tag{33.6}
$$
在第一段的整个区间，该界可以取到等号。

**证明。** 函数 $G_d(t)=h(t)+t\log(d-1)$ 在 $0<t<1$ 的导数为
$$
 G_d'(t)=\log\frac{(1-t)(d-1)}{t}.
$$
所以它在 $0\le t\le1-1/d$ 递增，并在 $t=1-1/d$ 达到其最大值 $\log d$。若 $\delta\le1-1/d$，由引理33.1得 $\delta_{\rm spec}\le\delta$，利用该段单调性将 (33.4) 右侧替换为 $G_d(\delta)$。若 $\delta>1-1/d$，只用每个 $d$ 维态的熵位于 $[0,\log d]$，故熵差不超过 $\log d$。这就给 (33.5) 与 (33.6)。

最后，对任意第一段内的 $\delta$，取定理33.3等号中的两个概率向量作同一基下的对角矩阵。它们迹距离恰为 $\delta$，矩阵熵等于概率熵，故在第一段处处可取等。证毕。

我们在第二段使用的是通用上界 $\log d$，而不声称通过以上简单谱比较已经证明固定大迹距离时的最尖锐函数形式。直接把 $\delta_{\rm spec}\le\delta$ 代入 $G_d$ 在第二段递减处是不合法的。清楚区分这两个区间，才能避免将一个正确的小距离连续性证明错误推广。

对固定维数 $d$，$\omega_d(\delta)\to0$ 当 $\delta\downarrow0$，所以 (33.6) 给熵在整个半正定迹一集合（包括奇异态）上关于迹距离的一致连续性。更进一步当 $\delta$ 小时，$h(\delta)=\delta\log(1/\delta)+O(\delta)$，故模连续性的量级为 $\delta\log(1/\delta)$ 加上维数项 $\delta\log(d-1)$，而非全局线性。

## 33.5　为什么不能期待无维数因素的线性熵界

**命题 33.5（线性模与维数无关连续性的障碍）。** 不存在有限全局常数 $L$ 使得在任意固定 $d\ge2$ 的全态集合上 $|S(\rho)-S(\sigma)|\le L\delta$。若维数可任意增长，也不存在与维数无关、当 $\delta\downarrow0$ 趋于零的熵一致连续模。

**证明。** 固定 $d\ge2$，取定理33.4的对角等号例。其熵差至少为 $-\delta\log\delta$，所以熵差除以 $\delta$ 至少为 $-\log\delta\to\infty$。故无有限全局 Lipschitz 常数。

再考虑维数随正数 $\delta$ 改变的同一例子。令整数 $d(\delta)=1+\lceil e^{1/\delta}\rceil$。其熵差为 $h(\delta)+\delta\log(d(\delta)-1)\ge1$，而迹距离就是 $\delta\to0$。于是任何与维数无关且趋零的上界都不可能成立。证毕。

这一结论同样说明，只知道两个高维有限矩阵态的迹距离很小，若要比较熵仍需知道维数或额外的谱约束。对于固定有限维任务，(33.6) 提供了一个统一而明确的误差证书；若另外能直接估计有序谱差，使用 (33.4) 可能更锋利。

## 习题

<div data-mb-exercise="ch33-ex01">

**33.1　最大耦合的具体矩阵。** 取 $p=(1/2,1/3,1/6)$、$q=(1/3,1/3,1/3)$。求 $\varepsilon$ 及引理33.2的联合概率矩阵，并验证不相等事件的概率。

</div>

<div data-mb-exercise="ch33-ex02">

**33.2　相同谱而矩阵不同。** 取 $\rho=|e_1\rangle\langle e_1|$、$\sigma=|e_2\rangle\langle e_2|$ 为二维空间的两个正交纯态。计算 $\delta_{\rm spec},\delta$ 及熵差，解释为什么 (33.1) 可以严格不等。

</div>

<div data-mb-exercise="ch33-ex03">

**33.3　二维尖锐例。** 取 $\rho=\operatorname{diag}(1,0)$、$\sigma=\operatorname{diag}(9/10,1/10)$。求迹距离及熵差，并核对 (33.6) 的第一段等号。

</div>

<div data-mb-exercise="ch33-ex04">

**33.4　三维最大熵差。** 取 $\rho=\operatorname{diag}(1,0,0)$、$\sigma=I_3/3$。求迹距离及熵差，检查它为何正位于 (33.5) 两段的连接点。

</div>

<div data-mb-exercise="ch33-ex05">

**33.5　给定谱误差的直接证书。** 若两个 $d=4$ 维态的有序谱全部差的绝对值和不超过 $1/5$，而只知道矩阵迹距离不超过 $1/3$，分别给出由 (33.4) 与 (33.6) 得到的熵差上界，并比较哪个更紧。

</div>

[查看本章题解](SOLUTIONS.md#第三十三章)
