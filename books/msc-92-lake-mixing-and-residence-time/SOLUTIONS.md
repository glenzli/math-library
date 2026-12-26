# 习题解答

## 第一章

<div data-mb-solution="ans-lake-single-half-life" data-mb-for="lake-single-half-life">

**练习 1.1。** $\lambda=50/500=1/10$，用天为时间单位。由 $e^{-t/10}=1/2$ 得半量时刻为 $10\log2$ 天。第十天质量为 $10e^{-1}\,\mathrm{kg}$，浓度为 $0.02e^{-1}\,\mathrm{kg/m^3}$。没有其它损失，累计出流质量必为 $10(1-e^{-1})\,\mathrm{kg}$。

</div>

<div data-mb-solution="ans-lake-series-swap" data-mb-for="lake-series-swap">

**练习 1.2。** 用正文公式，互换 $\lambda_1,\lambda_2$ 后分母与指数之差同时变号，积 $\lambda_1\lambda_2$ 不变，故最终出口记录相同；也可对卷积的积分换元 $s\mapsto t-s$。第一水区内的质量则分别为 $Me^{-\lambda_1t}$ 和 $Me^{-\lambda_2t}$。由于两容积不同且流量相同，两速率不同；任一 $t>0$ 的精确本地读数就能区分。两种情况下初始读数同为 $M$，不足以区分。

</div>

<div data-mb-solution="ans-lake-two-equal-mode" data-mb-for="lake-two-equal-mode">

**练习 1.3。** $f'(t)=\lambda^2e^{-\lambda t}(1-\lambda t)$，严格增到 $1/\lambda$ 后严格减，峰值密度为 $\lambda/e$。直接检验
$$
-\frac{d}{dt}\bigl((1+\lambda t)e^{-\lambda t}\bigr)=f(t).
$$
该项在零时为一、在无穷远趋于零，因此 $S(t)=(1+\lambda t)e^{-\lambda t}$。

</div>

<div data-mb-solution="ans-lake-many-equal-on-flow" data-mb-for="lake-many-equal-on-flow">

**练习 1.4。** 单区为 $\lambda e^{-\lambda t}$。若 $n$ 区密度有题中形式，与下一区卷积给出
$$
\int_0^t\frac{\lambda^n s^{n-1}e^{-\lambda s}}{(n-1)!}
  \lambda e^{-\lambda(t-s)}\,ds
=\frac{\lambda^{n+1}t^n e^{-\lambda t}}{n!}.
$$
归纳完成。若总体积为 $V$，每区 $V/n$，故每段 $\lambda=nQ/V$。利用卷积的独立变量表示，均值 $n/\lambda=V/Q$，方差 $n/\lambda^2=(V/Q)^2/n$。

</div>

<div data-mb-solution="ans-lake-equal-mean-crossing" data-mb-for="lake-equal-mean-crossing">

**练习 1.5。** 写 $x=tQ/V$，一湖剩余份额为 $e^{-x}$，两湖等容使每区速率翻倍，所以剩余份额为 $(1+2x)e^{-2x}$。两者比值的对数 $g(x)=\log(1+2x)-x$ 满足 $g(0)=0$、$g'(x)=(1-2x)/(1+2x)$。它在 $(0,1/2)$ 严格增，在 $(1/2,\infty)$ 严格减，且 $g(x)\to-\infty$。因此在 $x>1/2$ 有唯一零点；交点前双湖的剩余份额较大，交点后单湖较大。

</div>

## 第二章

<div data-mb-solution="ans-lake-network-closed-pocket" data-mb-for="lake-network-closed-pocket">

**练习 2.1。** 第一区按速率 $2/4=1/2$ 指数排出，第二区始终保有初始的一半，所以 $S_p(t)=(e^{-t/2}+1)/2$，$f_p(t)=-S'_p(t)=e^{-t/2}/4$。其在 $[0,\infty)$ 的积分仅为 $1/2$；可在扩展时间轴加一个质量 $1/2$ 的点 $T=+\infty$，记录一直没有离开的标记，此时整体平均离开时间为 $+\infty$。

</div>

<div data-mb-solution="ans-lake-network-moments" data-mb-for="lake-network-moments">

**练习 2.2。** 记 $H=(-K)^{-1}$。$H$ 的两列和分别是 $5/2,3/2$。平方矩阵 $H^2$ 的两列分别为 $(11/4,5/2)^{\mathsf T}$、$(5/4,3/2)^{\mathsf T}$。从第一湖投入时二阶矩为 $2(11/4+5/2)=21/2$，方差为 $21/2-(5/2)^2=17/4$；第二湖投入时二阶矩为 $2(5/4+3/2)=11/2$，方差为 $11/2-(3/2)^2=13/4$。二阶矩和方差均用天的平方计。

</div>

<div data-mb-solution="ans-lake-network-inlet-vs-instant" data-mb-for="lake-network-inlet-vs-instant">

**练习 2.3。** 两区的平均停留时间分别为 $4/2=2$、$8/1=8$。按入流分配，概率是 $(2/3,1/3)$，均值为 $4$，恰好等于 $12/3$。等分标记时概率是 $(1/2,1/2)$，均值为 $5$。投入分配改变了短、长停留时间两组的加权比例，不改变每个区内部的排出过程。

</div>

<div data-mb-solution="ans-lake-network-uniformization" data-mb-for="lake-network-uniformization">

**练习 2.4。** 代入得到
$$
P=\begin{pmatrix}1/2&1/4\\1/2&1/4\end{pmatrix},
\qquad
P^2=\begin{pmatrix}3/8&3/16\\3/8&3/16\end{pmatrix}.
$$
列和分别为 $3/4,3/8$，故离开份额较小的一列也至少为 $\delta=1/4$。固定一天时，级数中 $k_0=2$ 项的系数为 $2e^{-2}$，因此每一天至多保留 $\eta=1-\tfrac12e^{-2}$ 倍，连续 $k$ 天上界为 $\eta^k$。这只是从其中一项得到的上界，不是精确衰减曲线。

</div>

<div data-mb-solution="ans-lake-network-flow-rescale" data-mb-for="lake-network-flow-rescale">

**练习 2.5。** 各率随通量同时乘 $c$，所以 $K_{\mathrm{new}}=cK_{\mathrm{old}}$，剩余份额为 $\boldsymbol 1^{\mathsf T}e^{ctK_{\mathrm{old}}}p=S_{\mathrm{old},p}(ct)$。路径性质在 $c>0$ 时保持，离开时间分布等于将旧变量除以 $c$，从而均值乘 $c^{-1}$、方差乘 $c^{-2}$。即使两模型均值成此比例，对出流浓度仍须按其时间参数分别比较。

</div>
