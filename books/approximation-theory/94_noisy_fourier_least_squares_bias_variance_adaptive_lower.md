# 第九十四章 有噪 Fourier 最小二乘的偏差—方差平衡与自适应下界

上一章构造了稳定的随机 Fourier 最小二乘，在有限点值预算下控制整个函数的恢复误差，但实际测量还可能带有噪声。本章将确定性的有界扰动和独立观测噪声分开处理：前者由反算子的范数控制，后者由条件协方差的迹控制。随后从一族实 Fourier 符号扰动函数与 Gaussian 似然比较出发，证明即使允许随机、自适应选择全部测量位置也无法突破的噪声误差下界。

## 94.1 确定有界噪声的稳定性

使用第93章通过 Gram 检查的设计，即 $\lambda_{\min}(G)\ge1/2$。现观测值为 $y_i=f(X_i)+\xi_i$，假定 $|\xi_i|\le\delta$，允许噪声依赖全部位置甚至函数。令 $A$ 为 $N\times m$ 设计矩阵，其第 $i$ 行为 $v(X_i)^*$，故 $G=A^*A/N$。固定 $P_mf$ 的系数 $a$，有

$$
\widehat a-a=G^{-1}z+(A^*A)^{-1}A^*\xi,
\qquad z=\frac1N A^*(f(X_i)-P_mf(X_i))_{i=1}^N.
$$

后一项中的线性最小二乘反算子 $L=(A^*A)^{-1}A^*$ 满足 $LL^*=(A^*A)^{-1}$，所以

$$
\|L\|=\frac1{\sqrt{N\lambda_{\min}(G)}}\le\sqrt{2/N}.
$$

由 $\|\xi\|_2\le\sqrt N\delta$，系数噪声误差不超过 $\sqrt2\delta$，该上界与所选基函数数目无关。结合上一章的混叠均方界、正交性与 Minkowski 不等式，得到

$$
\big(\mathbb E\|f-\widehat f\|_2^2\big)^{1/2}
\le\sqrt{1+8m/N}\|f-P_mf\|_2+\sqrt2\delta.
$$

这里期望仅对已接受设计；即使噪声非独立或非随机，上式仍成立。反方向也存在不可消除的 $\delta$ 平台：对 $0<\delta\le1$，取两个常数函数 $f_+=\delta,f_-=-\delta$，它们都在混合 Sobolev 单位球内。分别选择噪声 $-\delta,+\delta$，所有查询都得到零，因此任何自适应算法均收到相同数据。对每个随机内部种子，三角不等式给两个恢复误差之和至少 $2\delta$；进一步平方和至少 $2\delta^2$，所以最坏均方根误差至少 $\delta$。因此这里的平台数量级是真实的，而非分析技巧导致。

## 94.2 独立零均值噪声的精确方差迹

现在使用实值函数与完整相反频率对的实正交 Fourier 基，令观测噪声在给定接受设计后相互独立、均值零、方差 $\sigma^2$。即使采样位置经拒绝而条件化，噪声仍是在最终接受位置上才独立取得，因此该条件假设合法。

由于系数分解为确定于位置的混叠误差和噪声误差，交叉项的条件期望为零。由 $\operatorname{Cov}(\xi\mid X)=\sigma^2 I_N$，

$$
\operatorname{Cov}(L\xi\mid X)
=\sigma^2 LL^*=\frac{\sigma^2}{N}G^{-1}.
$$

所以噪声系数的条件均方误差恰为

$$
\mathbb E(\|L\xi\|^2\mid X)=\frac{\sigma^2}N\operatorname{tr}(G^{-1})
\le\frac{2\sigma^2m}{N}.
$$

这与有界噪声中的统一 $\delta$ 平台不同：独立噪声的平均作用会随 $N$ 增大而减小，但估计系数越多，总方差越大。综合得到混合 Sobolev 单位球上的风险上界

$$
\boxed{
\sup_{\|f\|_{H_{\boldsymbol r}}\le1}\mathbb E\|f-\widehat f\|_2^2
\le(1+8m/N)\sigma_{m+1}^2+\frac{2\sigma^2 m}{N}.}
$$

这里 $\sigma_{m+1}$ 是第92章嵌入的奇异值，并非噪声标准差 $\sigma$ 的下标。第一项是近似尾和采样混叠之和，第二项是观测噪声引入的方差。

## 94.3 自适应查询下的 Gaussian 风险下界

为给出匹配噪声误差量级，考虑模型

$$
Y_i=f(X_i)+\sigma Z_i,\qquad Z_i\sim\mathcal N(0,1)
$$

独立，$\sigma>0$。允许查询点 $X_i$ 由全部前 $i-1$ 次观测及独立随机种子决定，恢复函数也可是任意非线性估计器。仍取按权重非减排序的实正交 Fourier 基 $(e_j)$，它满足 $\|e_j\|_\infty\le\sqrt2$，记相应权重 $w_j=1/\sigma_j$。

固定整数 $m$ 和正数 $a$，构造符号参数族

$$
f_\varepsilon=a\sum_{j=1}^m\varepsilon_j e_j,\qquad
\varepsilon\in\{-1,1\}^m.
$$

只要 $a\le1/(w_m\sqrt m)$，由于 $\|f_\varepsilon\|_{H_{\boldsymbol r}}^2=a^2\sum_{j=1}^m w_j^2\le a^2mw_m^2$，全部函数属于单位球。设 $P_\varepsilon$ 为包含算法独立随机种子和 $N$ 个实观测的联合分布。对于只在第 $j$ 个符号上不同的相邻参数 $\varepsilon,\varepsilon'$，两函数逐点差的绝对值不超过 $2\sqrt2 a$。

即使查询自适应，给定同一个历史和算法种子，两种假设下使用的查询位置相同；各条件观测律为方差 $\sigma^2$ 的正态分布，均值差至多 $2\sqrt2a$。两个同方差正态的相对熵为均值差平方除以 $2\sigma^2$（直接对两个密度的对数比积分得到）。将联合密度按历史逐步分解，对数比成为各条件对数比之和，随机种子分布一致不贡献相对熵。因此

$$
\operatorname{KL}(P_\varepsilon\mid P_{\varepsilon'})
\le N\frac{(2\sqrt2a)^2}{2\sigma^2}
=\frac{4Na^2}{\sigma^2}.
$$

这里 padding 到恰好 $N$ 次查询不增大硬预算，也允许算法较早停止。取 $a\le\sigma/(4\sqrt N)$，则相对熵不超过 $1/4$。使用标准概率不等式 Pinsker（对任意概率 $P,Q$，$\|P-Q\|_{\rm TV}\le\sqrt{\operatorname{KL}(P\mid Q)/2}$），得到这些相邻参数的总变差至多 $1/\sqrt8<1/2$。

对任意恢复输出 $\widehat f$，逐坐标按 $\operatorname{sgn}\langle\widehat f,e_j\rangle$ 估计相应符号；零值可任选符号。若第 $j$ 个符号猜错，其平方系数误差至少 $a^2$。对一对仅第 $j$ 符号不同的参数，任意测试事件的两错误概率之和至少 $1-\|P_\varepsilon-P_{\varepsilon'}\|_{\rm TV}\ge1/2$：这是总变差定义应用于判定某符号的事件。对所有符号均匀平均，每个 $j$ 的错误概率至少 $1/4$。由 Bessel 不等式，

$$
2^{-m}\sum_\varepsilon\mathbb E_\varepsilon\|\widehat f-f_\varepsilon\|_2^2
\ge a^2\sum_{j=1}^m\mathbb P(\text{第 }j\text{ 个符号错误})
\ge ma^2/4.
$$

所以均匀平均风险已提供最坏风险的下界。最终取 $a=\min(1/(w_m\sqrt m),\sigma/(4\sqrt N))$，得任何这样的算法满足

$$
\boxed{
\sup_{\|f\|_{H_{\boldsymbol r}}\le1}
\mathbb E\|\widehat f-f\|_2^2
\ge c\min\left(\sigma_m^2,\frac{\sigma^2 m}{N}\right)
}
$$

其中可取统一常数 $c=1/64$。该证明允许查询依赖先前观测与随机性，并没有假定所有算法都是预先固定的最小二乘。

## 94.4 噪声主导区的锐数量级

假设 $\sigma>0$ 固定，$N\to\infty$。由第92章

$$
\sigma_m^2\asymp m^{-2s}(1+\log m)^{2s(\nu-1)}.
$$

令 $R=N/\sigma^2$，在大 $R$ 下取

$$
m\asymp R^{1/(2s+1)}(1+\log R)^{2s(\nu-1)/(2s+1)}.
$$

因 $\log m\asymp\log R$，直接代入可验证

$$
m^{-2s}(1+\log m)^{2s(\nu-1)}
\asymp m/R
\asymp R^{-2s/(2s+1)}(1+\log R)^{2s(\nu-1)/(2s+1)}.
$$

每个 $r_i>1/2$，特别 $s>1/2$，所以 $m$ 的多项式增长指数严格小于1。固定 $\sigma>0$ 时 $8m\log(2m)\le N$ 对充分大的 $N$ 成立，可以采用上一章的良好 Gram 设计；按实基的完整频率对调整 $m$ 至多一项不改变数量级。由上节风险下界和第94.2节最小二乘风险上界匹配，可得这一固定正噪声渐近区间的最优均方风险：

$$
\boxed{
\inf_{\widehat f}\sup_{\|f\|_{H_{\boldsymbol r}}\le1}
\mathbb E\|\widehat f-f\|_2^2
\asymp
(\sigma^2/N)^{2s/(2s+1)}
(1+\log(N/\sigma^2))^{2s(\nu-1)/(2s+1)}.}
$$

其中上确界针对独立 Gaussian 观测噪声，下确界允许全部有 $N$ 次预算的随机自适应查询及任意输出。对应的均方根误差由两边取平方根得到。

若噪声标准差还随 $N$ 趋向零，所给最平衡的 $m$ 可能超过设计允许的 $N/\log N$，此时不能继续声称上述噪声主导公式适用；应改用第93章的实际采样预算及本章的逐个 $m$ 上下界。特别 $\sigma=0$ 时 Gaussian 相对熵论证不适用，本章没有由它证明无噪随机点值恢复的最优对数因子。

## 习题

<div data-mb-exercise="ch94-ex01">

推导良好 Gram 设计下有界噪声反算子范数，并用两个无法区分的常数函数证明确定有界噪声的均方根平台下界，允许算法内部随机化。

</div>
<div data-mb-exercise="ch94-ex02">

严格计算独立零均值噪声的条件系数协方差及其迹，说明为何不需要把混叠误差本身视为零均值噪声。

</div>
<div data-mb-exercise="ch94-ex03">

对符号参数族证明 Sobolev 单位球约束，并用条件 Gaussian 似然比逐步证明自适应查询下的相对熵上界。

</div>
<div data-mb-exercise="ch94-ex04">

利用相邻参数的总变差界和逐坐标符号错误，完整证明风险下界 $c\min(\sigma_m^2,\sigma^2m/N)$。说明为何该下界也覆盖非线性恢复。

</div>
<div data-mb-exercise="ch94-ex05">

依次对 $\boldsymbol r=(1,1,2)$ 与 $\boldsymbol r=(2,3)$，求固定正噪声时的最优均方风险及均方根误差量级，并给出平衡截断维数的数量级。

</div>

[本章习题解答](SOLUTIONS.md#第九十四章)
