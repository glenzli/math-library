# 第三十九章　厚尾热阻集中在少数层时，归一化温度曲线的随机涨落究竟有多大

上章表明 Pareto 热阻没有有限均值时，等效导热率可能趋零。本章不只研究总热阻，还看在固定位置之间各段的热阻占整个区间热阻的比例。方程 (38.2) 使这些比例正好等于归一化温度的增量。当 $0<\alpha<1$，各段总热阻极限成为独立的正稳定变量，其归一化比例具有不消失的随机涨落。我们计算这些比例的精确均值与协方差，同时比较 $\alpha=1$ 时恢复确定温度直线的情况。

## 39.1　独立块热阻与归一化的稳定增量

沿用 (38.1) 与 (38.2)，固定 $0=x_0<x_1<\cdots<x_k=1$，块长 $t_i=x_i-x_{i-1}>0$，$\sum_i t_i=1$。令整数截点 $m_i=\lfloor nx_i\rfloor$（$m_k=n$），各块归一化热阻为
$$
 Z_{i,n}=n^{-1/\alpha}(S_{m_i}-S_{m_{i-1}}).
$$
对于 $0<\alpha<1$，块之间独立。依据 (38.4)，对任意固定 $\lambda_i\ge0$，
$$
 \mathbb E e^{-\sum_i\lambda_i Z_{i,n}}
 =\prod_i\phi(\lambda_i n^{-1/\alpha})^{m_i-m_{i-1}}
 \longrightarrow \prod_i e^{-c_\alpha t_i\lambda_i^\alpha}.
 \tag{39.1}
$$

**定理 39.1（固定块增量的稳定比例极限）。** 在 $0<\alpha<1$ 情形，向量 $(Z_{1,n},\ldots,Z_{k,n})$ 依分布趋于独立的正稳定随机变量 $(Z_1,\ldots,Z_k)$，其中
$$
 \mathbb E e^{-\lambda Z_i}=e^{-c_\alpha t_i\lambda^\alpha}.
 \tag{39.2}
$$
记 $Z=\sum_iZ_i$，$P_i=Z_i/Z$，则各块温度增量的联合极限为 $(P_1,\ldots,P_k)$。对任意固定位置而非恰好位于网格的点，同样成立。

**证明。** 单个块的变换极限已由 (39.1) 给出；由 Laplace 连续性定理和与 (38.5) 同样的正性论证，其极限是严格正、有限的随机变量，具有 (39.2) 的分布。各有限样本块独立，边际依分布收敛推出联合收敛到独立边际的乘积法，亦可直接从联合 Laplace 变换写成乘积验证。连续映射 $(z_i)\mapsto(z_i/\sum_j z_j)$ 在正总和处连续，故根据 (38.2)，各块在网格端点的温度增量趋于所述比值。

对于任意固定 $x$，其所在层的线性插值与左侧网格值之差不超过 $B_{\lfloor nx\rfloor+1}/S_n$（若 $x<1$；$x=1$ 无误差）。由于 $B_j/S_n$ 在同一 $n$ 中交换对称且和为一，每个比例均值为 $1/n$。Markov 不等式说明这个差值趋零依概率。有限个固定位置可用并集界同时处理，因而不改变有限维分布极限。证毕。

这里的结论仅针对任意有限个固定位置的联合分布，并未宣称逐样本一致收敛、某种函数空间拓扑中的收敛或随机路径连续。每个有限样本的温度曲线连续，厚尾极限却可能具有突然集中的温差；有限维结论不需要先处理这些路径正则性细节。

## 39.2　正稳定比例的精确协方差

为使计算清晰，暂取独立非负随机变量 $Z_i$ 的 Laplace 变换为 $e^{-c_i\lambda^\alpha}$，其中各尺度 $c_i>0$，$0<\alpha<1$。定义 $c=\sum_i c_i$、$w_i=c_i/c$，$P_i=Z_i/Z$。各归一化分量在 $[0,1]$ 之间且 $\sum_iP_i=1$，所以它们的所有矩均存在，尽管 $Z_i$ 自身的均值不有限。

**定理 39.2（稳定比例的一阶与二阶矩）。** 有
$$
 \mathbb E P_i=w_i,\qquad
 \mathbb E P_iP_j=\alpha w_iw_j\quad(i\ne j),\qquad
 \mathbb E P_i^2=\alpha w_i^2+(1-\alpha)w_i .
 \tag{39.3}
$$
因此
$$
 \operatorname{Cov}(P_i,P_j)
 =(1-\alpha)\big(\delta_{ij}w_i-w_iw_j\big).
 \tag{39.4}
$$

**证明。** 对正的 $Z$ 使用
$Z^{-1}=\int_0^\infty e^{-\lambda Z}d\lambda$、
$Z^{-2}=\int_0^\infty\lambda e^{-\lambda Z}d\lambda$。
因为积分非负，Tonelli 定理允许与期望交换。对固定 $\lambda>0$，$z e^{-\lambda z}$、$z^2e^{-\lambda z}$ 有界，在 $\lambda$ 的紧正邻域内也有统一界，故可对 Laplace 变换求一阶、二阶导数得到指数加权矩。

利用独立性和 $-\frac d{d\lambda}e^{-c_i\lambda^\alpha}
 =c_i\alpha\lambda^{\alpha-1}e^{-c_i\lambda^\alpha}$，
$$
 \mathbb EP_i=\int_0^\infty c_i\alpha\lambda^{\alpha-1}
                              e^{-c\lambda^\alpha}d\lambda=\frac{c_i}c .
$$
对 $i\ne j$，由两个上述加权一阶矩的乘积，
$$
 \mathbb EP_iP_j
 =c_i c_j\alpha^2\int_0^\infty\lambda^{2\alpha-1}
                 e^{-c\lambda^\alpha}d\lambda
 =\frac{\alpha c_i c_j}{c^2}.
$$
两次积分均由换元 $v=c\lambda^\alpha$ 得出，分别剩下 $\int e^{-v}dv$ 与 $\int ve^{-v}dv$，均等于一。

对平方项，因 $\sum_jP_j=1$，直接写
$\mathbb EP_i^2=\mathbb EP_i-\sum_{j\ne i}\mathbb EP_iP_j
 =w_i-\alpha w_i(1-w_i)$，得第三式。这避免对本身没有有限矩的 $Z_i$ 作未经指数截断的平方计算。最后由协方差定义整理即为 (39.4)。证毕。

对上一节的块而言，$c_i=c_\alpha t_i$，所以 $w_i=t_i$。式 (39.4) 中的负交叉协方差体现总温差固定：某段的归一化温差上升，必以包括其他段在内的总和补偿。这里接近的是“稳定变量的比例”，不是把块增量本身误写为独立 Gamma 或 Dirichlet 变量；仅靠一、二阶矩不能识别其完整联合分布。

## 39.3　温度涨落有桥形协方差，但没有缩小的幅度

在任意固定 $0<x\le y<1$ 的三个块 $[0,x],[x,y],[y,1]$（$x=y$ 时用两块），设其极限温度为 $U(x)=P_1$、$U(y)=P_1+P_2$。由 (39.3)、(39.4)，在相应有限维极限中，
$$
 \mathbb E U(x)=x,\qquad
 \operatorname{Cov}(U(x),U(y))
   =(1-\alpha)(\min(x,y)-xy).
 \tag{39.5}
$$
例如 $x<y$ 时右侧为 $(1-\alpha)x(1-y)$：这是 $\operatorname{Var}(P_1)+\operatorname{Cov}(P_1,P_2)$，将权重分别取 $x,y-x$ 即得。端点设 $U(0)=0,U(1)=1$，公式直接适用。因为有限维的原温度向量值总在 $[0,1]$，均值与二阶矩是有界连续测试函数（在 $\mathbb R^k$ 中可作有界延拓），故定理39.1 的分布收敛还使原温度的均值与协方差收敛到 (39.5)。

特别地，对每个固定 $x\in(0,1)$，
$$
 \lim_{n\to\infty}\operatorname{Var}(U_n(x))
       =(1-\alpha)x(1-x)>0 .
 \tag{39.6}
$$
所以尽管均值温度是线性的，内部温度依概率并不趋向这条确定直线。未归一化温度协方差还需要乘固定温差 $D^2$。这个协方差核的形状与第三十四章 Brownian bridge 的核相同，但涨落幅度是常数量级，极限变量始终有界且非退化，故不能将它识别成 Gaussian 桥。

还可从单层权重看到厚尾集中。记 $W_{i,n}=B_i/S_n$，它们交换对称，均值为 $1/n$。令 $a_n=\operatorname{Var}(W_{1,n})$，由总和为一，任意不同两项协方差为 $-a_n/(n-1)$。

**推论 39.3（归一化热阻的平方集中量）。** 对 $0<\alpha<1$，
$$
 \lim_{n\to\infty}\mathbb E\sum_{i=1}^n W_{i,n}^2=1-\alpha.
 \tag{39.7}
$$

**证明。** 对 $0\le m,l\le n$，上述交换性与计数给
$$
 \operatorname{Cov}(U_n(m/n),U_n(l/n))
  =\frac{n^2a_n}{n-1}
       \left(\min(m/n,l/n)-\frac{ml}{n^2}\right).
$$
令 $m=l=\lfloor n/2\rfloor$，由定理39.1 和 (39.6)，括号趋 $1/4$，左侧趋 $(1-\alpha)/4$，故 $n^2a_n/(n-1)\to1-\alpha$。另一方面
$\mathbb E\sum W_{i,n}^2=n(a_n+1/n^2)=n a_n+1/n$，代入前式及 $(n-1)/n\to1$，得结论。证毕。

如果所有层恰好同权，则平方集中量为 $1/n$；如果全部权重集中在一层，则平方集中量为一。式 (39.7) 的非零极限定量说明厚尾模型下单层权重并不会全部达到同阶均匀的微小值。它不是对每个样本的相同集中量的主张。

## 39.4　临界指数下却恢复比例的确定性

当 $\alpha=1$，由定理38.4 对 $m=\lfloor nx\rfloor$ 的独立同分布部分和，
$$
 \frac{S_m}{n\log n}
 =\frac{m}{n}\frac{\log m}{\log n}
                     \frac{S_m}{m\log m}
 \longrightarrow x\quad\text{依概率}\qquad(0<x\le1).
$$
再除以 $S_n/(n\log n)\to1$，得 $S_m/S_n\to x$ 依概率。因此插值后的固定位置温度也趋于 $x$（插值误差用第39.1节的 $1/n$ 均值界）。还可以将这种固定点收敛加强成为一致收敛依概率：

**命题39.4（临界温度直线的一致概率极限）。** 当 $\alpha=1$，
$$
 \sup_{x\in[0,1]}|U_n(x)-x|\longrightarrow0\quad\text{依概率}.
 \tag{39.8}
$$

**证明。** 对任意 $\epsilon>0$，固定整数 $M$ 使 $1/M<\epsilon/2$。在有限网格 $\{j/M:0\le j\le M\}$ 上，前述固定点收敛与并集界给
$\max_j|U_n(j/M)-j/M|\le\epsilon/2$ 的概率趋一。因为 $U_n$ 逐样本单调不减，若 $x$ 落在相邻两网格点之间，它的值夹在两端 $U_n$ 值之间，故 $|U_n(x)-x|\le\epsilon/2+1/M<\epsilon$。由此得 (39.8)。证毕。

两个厚尾区间的导热率均趋零，但温度剖面截然不同：$\alpha=1$ 的确定直线可以在一致范数意义下依概率恢复，$0<\alpha<1$ 则内部固定点仍保留非零方差。以总表观导热率的退化与否为判断依据，不能区分这种内部剖面的差别。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 对 $0<\alpha<1$、固定块长 $t_1=1/3,t_2=2/3$，写出两个块热阻极限的联合 Laplace 变换，并求归一化第一块比例的均值和方差。两块之间的协方差是多少？

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 取三个块长 $1/4,1/4,1/2$，$\alpha=1/2$。计算归一化块比例的完整 $3\times3$ 协方差矩阵，核对各行和为零。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 在 $\alpha=2/3$ 时，求 $U_n(1/4),U_n(3/4)$ 的方差极限与协方差极限，并说明为什么这些固定点边际不可能是非退化 Gaussian 分布。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 不依赖 Laplace 变换，利用 $W_{i,n}$ 的交换性、总和恒一与 $\operatorname{Var}(W_{1,n})=a_n$，重新推导推论39.3 中的有限层部分和协方差公式。若 $0<\alpha<1$ 且其极限为 (39.5)，求平方集中量的极限。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 在 $\alpha=1$ 的临界模型中，对固定 $x=1/3$ 推导温度趋于 $1/3$ 的步骤。再用 (39.8) 及有界性证明该点方差趋于零，并说明有限样本的交换性仍给精确平均，而不是近似平均。

</div>
