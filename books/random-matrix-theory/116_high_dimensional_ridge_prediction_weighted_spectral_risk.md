# 第一百一十六章　高维岭回归的预测风险：从总体加权谱到最优正则参数

上一章的总体加权预解式不仅能读取样本特征向量的平均方向份额，也能计算高维回归的预测误差。如果参数数目与训练样本数同阶，经典的固定维数方差近似不再适用；在有色总体协方差下，仅知道样本谱的普通密度还不够，因为测试误差由总体协方差加权。本章把这一点写成精确的条件风险公式，再用上一章的确定性等价求出其高维极限。

## 116.1　模型、训练误差与范数分解

沿用第一百一十四章的独立条目与总体协方差条件，$p/n\to\gamma>0$。记未作样本数归一化的训练设计矩阵为
$$
L=X_n^*\Sigma_p^{1/2}\quad(n\times p),\qquad
S=L^*L/n .
$$
设未知参数 $\theta\in\mathbb C^p$ 和误差 $\epsilon\in\mathbb C^n$ 独立于设计矩阵且相互独立，均值分别为零，其二阶矩满足
$$
\mathbb E(\theta\theta^*)=\frac{\tau^2}{p}I_p,\qquad
\mathbb E(\epsilon\epsilon^*)=\sigma^2 I_n
$$
其中 $\tau^2,\sigma^2\ge0$。观测响应为 $y=L\theta+\epsilon$。并不要求参数或噪声具有高斯分布，只使用给定的中心化与协方差假设。对固定正则参数 $\lambda>0$，岭估计为
$$
\widehat\theta_\lambda=(S+\lambda I)^{-1}L^*y/n.
$$
新测试向量 $x_0$ 独立于前述随机量，满足 $\mathbb E x_0x_0^*=\Sigma_p$。我们定义条件超额预测风险，即对 $\theta,\epsilon,x_0$ 取期望而将训练设计 $L$ 固定：
$$
\mathcal E_{n}(\lambda)
=\mathbb E\bigl[|x_0^*(\widehat\theta_\lambda-\theta)|^2\mid L\bigr].
\tag{116.1}
$$
如要预测带独立均值零测试噪声、方差 $\sigma^2$ 的新响应，则总均方风险还应加上不可约噪声 $\sigma^2$。本文所用的风险包含参数随机性与训练噪声的平均，不是对每个固定未知参数方向的最坏风险。

**命题 116.1（有限维条件风险的迹公式）。** 记 $R_\lambda=(S+\lambda I)^{-1}$，$\gamma_n=p/n$。则
$$
\mathcal E_n(\lambda)
=\tau^2\lambda^2\operatorname{tr}_p(\Sigma_p R_\lambda^2)
+\sigma^2\gamma_n\operatorname{tr}_p(\Sigma_p R_\lambda S R_\lambda).
\tag{116.2}
$$

**证明。** 将 $y=L\theta+\epsilon$ 代入估计量，利用 $R_\lambda S=I-\lambda R_\lambda$，
$$
\widehat\theta_\lambda-\theta
=-\lambda R_\lambda\theta+R_\lambda L^*\epsilon/n .
$$
固定训练设计后，两项的交叉二阶期待为零，因为 $\theta,\epsilon$ 均中心化且相互独立。误差向量的条件二阶矩为
$$
\frac{\tau^2\lambda^2}{p}R_\lambda^2+
\frac{\sigma^2}{n}R_\lambda S R_\lambda.
$$
再利用独立测试向量的二阶矩 $\Sigma_p$，条件风险恰为误差向量二阶矩与 $\Sigma_p$ 的迹内积，得到 (116.2)。证毕。

这里第一项包含收缩原参数产生的偏差的均方代价，第二项是训练噪声经估计器传播造成的方差。即使 $\Sigma_p$ 与 $S$ 不交换，公式仍成立，且不能将 $\Sigma_p$ 简单替换为其平均特征值。

## 116.2　权重谱测度与负轴导数

定义总体加权的有限非负谱测度
$$
\omega_n=\frac1p\sum_{i=1}^p (u_i^*\Sigma_p u_i)\,\delta_{\lambda_i(S)} ,
$$
其中 $u_i$ 为样本协方差的一组规范正交特征向量。其总质量为 $\operatorname{tr}_p\Sigma_p$，由总体谱弱收敛趋于 $h_1=\int a\,dH(a)$。且 $\omega_n\le M\nu_n$，故在上一章的概率一事件上它是紧的。其负轴 Stieltjes 变换为
$$
T_n(s)=\operatorname{tr}_p(\Sigma_p(S+sI)^{-1}).
$$

**引理 116.2（加权总体测度的确定极限）。** $\omega_n$ 几乎必然弱收敛至具有总质量 $h_1$ 的有限非负测度 $\omega$，且对任意固定 $s>0$，
$$
T(s):=\lim_n T_n(s)=\int\frac{d\omega(x)}{s+x}
=\int\frac{a}{s(1+a v_s)}dH(a),
\tag{116.3}
$$
其中 $v_s>0$ 为 (115.5) 的伴随标量。并且
$$
\lim_n\operatorname{tr}_p(\Sigma_p(S+sI)^{-2})=-T'(s).
\tag{116.4}
$$

**证明。** 用第一百一十五章定理 115.3 取 $f(a)=a$，在所有正有理数 $s$ 同时取得 (116.3) 的极限值。$\omega_n$ 的总质量有界且由 $\omega_n\le M\nu_n$ 一致紧，因此任何弱子列极限的负轴变换都必须具有上述值。解析恒等定理与 Stieltjes 反演（对有限非负测度同样适用）给唯一性，所以整个经验加权测度收敛；通过对有界连续函数 $(x+s)^{-1}$ 取积分，所有 $s>0$ 的收敛也随之成立。总质量由对常数一取积分得到。

对固定 $s>0$，函数 $(x+s)^{-2}$ 在非负轴上有界连续，故弱收敛直接给出 (116.4) 的左侧极限为 $\int(x+s)^{-2}d\omega(x)$。另一方面，对 $T(s)$ 的积分表达式求导，由固定 $s$ 小邻域内统一有界的导数和有限测度质量可知该求导合法，所以 $T'(s)=-\int(x+s)^{-2}d\omega(x)$。证毕。

**定理 116.3（高维岭预测风险极限）。** 对任意固定 $\lambda>0$，条件风险几乎必然收敛至确定函数
$$
\begin{aligned}
\mathcal E(\lambda)
&=-\tau^2\lambda^2T'(\lambda)
+\sigma^2\gamma\bigl(T(\lambda)+\lambda T'(\lambda)\bigr)\\
&=\int_{[0,\infty)}\frac{\tau^2\lambda^2+\sigma^2\gamma x}{(x+\lambda)^2}\,d\omega(x).
\end{aligned}
\tag{116.5}
$$

**证明。** 在有限维，$R_\lambda S R_\lambda=R_\lambda-\lambda R_\lambda^2$，因 $S$ 与自身预解式交换。用引理 116.2 对 (116.2) 的两种加权谱迹取极限，并令 $\gamma_n\to\gamma$，即得第一行公式。再将 $T$ 的积分表示及其导数表达代入，合并分式得第二行。所有测试函数在固定 $\lambda>0$ 时有界连续，所以无需另外证明加权谱的未正则逆矩可积。证毕。

第一行公式有助于实际计算，因为 $T(s)$ 可用一元单调方程求得；第二行则明确显示两类风险如何对不同样本特征值加权。

## 116.3　把标量方程的导数直接带入风险

令
$$
h(v)=\int\frac{a}{1+av}\,dH(a),\qquad
J(v)=\int\frac{a}{(1+av)^2}\,dH(a),\qquad
K(v)=\int\frac{a^2}{(1+av)^2}\,dH(a).
$$
因为总体支撑在紧区间，以上积分对于 $v>0$ 连续可微且 $h'(v)=-K(v)$。

**命题 116.4（标量导数与显式风险）。** 伴随方程 (115.5) 的正根 $v_s$ 在 $s>0$ 上可微，且
$$
v_s'=-\frac{v_s}{s+\gamma J(v_s)},\qquad
\mathcal E(\lambda)=
\tau^2\left[h(v_\lambda)-\frac{\lambda v_\lambda K(v_\lambda)}{\lambda+\gamma J(v_\lambda)}\right]
+\sigma^2\gamma\,\frac{v_\lambda K(v_\lambda)}{\lambda+\gamma J(v_\lambda)}.
\tag{116.6}
$$

**证明。** 方程写作 $1-sv-\gamma\int av/(1+av)dH=0$，其对 $v$ 的偏导数为 $-s-\gamma J(v)<0$。实隐函数定理给 $v_s$ 可微，并对方程求导得到所给 $v_s'$。又 $T(s)=h(v_s)/s$，所以
$$
T+sT'=(sT)'=h'(v_s)v_s'
=\frac{v_sK(v_s)}{s+\gamma J(v_s)},\qquad
-s^2T'=h(v_s)-s(T+sT').
$$
将两式代入 (116.5) 即为 (116.6)。证明同时包括 $H=\delta_0$ 的退化情况，此时 $J,K,h$ 均为零。证毕。

## 116.4　随机参数先验下的最优岭参数

**定理 116.5（最优正则参数的总体谱不变性）。** 假定 $\tau^2>0,\sigma^2>0$，且 $H$ 不是 $\delta_0$。高维预测风险 (116.5) 在 $\lambda>0$ 上有唯一全局最小点
$$
\lambda_*=\gamma\sigma^2/\tau^2.
\tag{116.7}
$$
它与总体谱具体形状无关，但最小风险值通常依赖总体谱。在有限维，若条件 $\omega_n((0,\infty))>0$ 成立，则同样的条件风险最优参数为 $\lambda_{*,n}=\gamma_n\sigma^2/\tau^2$。

**证明。** 对 (116.5) 的整体积分求导，得到
$$
\mathcal E'(\lambda)
=2(\tau^2\lambda-\sigma^2\gamma)
\int_{[0,\infty)}\frac{x}{(x+\lambda)^3}\,d\omega(x).
\tag{116.8}
$$
此处可在任意固定正 $\lambda$ 的紧邻域用有界导数控制积分。积分严格正：若 $\omega$ 全部质量落在零处，则 $sT(s)$ 恒等于总质量 $h_1$；反之由 (116.3)，$sT(s)=h(v_s)<h_1$，因为 $v_s>0$ 且 $H((0,\infty))>0$，矛盾。所以在 $\lambda_*$ 以下导数严格负，以上严格正，唯一最小点便为 (116.7)。有限维条件风险也有相同的积分形式，只需把 $\omega,\gamma$ 换成 $\omega_n,\gamma_n$；若正谱权重非零，相同导数推理得到有限维结论。证毕。

这个最优参数依赖于我们明确规定的随机各向同性参数先验、独立同方差噪声和同总体测试误差。如果参数向量固定并与总体方向有特殊关系，或采用异方差噪声和不同测试协方差，条件风险表达式可能改变，不能直接套用 (116.7)。

## 习题

[查看本章题解](SOLUTIONS.md#第一百一十六章)

<div data-mb-exercise="ch116-ex01">

**习题 116.1。** 若某有限训练设计具有 $S=cI_p$（$c>0$），且 $\operatorname{tr}_p\Sigma_p=m>0$，直接计算条件风险，并对 $\lambda$ 求导得到有限维最优参数。

</div>

<div data-mb-exercise="ch116-ex02">

**习题 116.2。** 令 $H=\delta_a$，其中 $a>0$。将 (116.6) 中的 $h,J,K$ 化为显式有理式，并写出从 (115.5) 得到的关于 $v_s$ 的二次方程。

</div>

<div data-mb-exercise="ch116-ex03">

**习题 116.3。** 当 $\tau^2=2,\sigma^2=1,\gamma=3$，求最优正则参数并判断风险在 $\lambda=1/2$、$\lambda=2$ 处分别是递增还是递减。

</div>

<div data-mb-exercise="ch116-ex04">

**习题 116.4。** 在定理 116.5 的正方差条件下，把 $\lambda_*$ 代入 (116.5)，简化最小风险为仅含 $T(\lambda_*)$ 的表达式；若还要预测带独立噪声的测试响应，应怎样调整该值？

</div>

<div data-mb-exercise="ch116-ex05">

**习题 116.5。** 固定总体谱而令 $\lambda\to\infty$。用积分风险表达式证明其极限是 $\tau^2h_1$，并分别解释偏差、训练噪声方差项在极限中的行为。

</div>
