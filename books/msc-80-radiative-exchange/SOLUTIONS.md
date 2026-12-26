# 习题解答

## 第一章　Lambert 核与角系数

<div data-mb-solution="radiative-spherical-view-factor-partition-proof" data-mb-for="radiative-spherical-view-factor-partition">

**练习 1.1 解。** 球腔核处处为总面积的倒数，因此 $F_{ij}=A_j/6$。三行均为 $(1/6,1/3,1/2)$。用面积 $(1,2,3)$，$W_{13}=1\cdot(1/2)=1/2$，而 $W_{31}=3\cdot(1/6)=1/2$，满足面积互易。

</div>

<div data-mb-solution="radiative-three-equal-zero-self-factors-proof" data-mb-for="radiative-three-equal-zero-self-factors">

**练习 1.2 解。** 面积相同，互易条件就是 $F_{ij}=F_{ji}$。记 $x=F_{12}$、$y=F_{13}$、$z=F_{23}$。由于对角为零，三行分别给 $x+y=1$、$x+z=1$、$y+z=1$。前两式相减得 $y=z$，第三式给 $y=z=1/2$，故 $x=1/2$。这组值非负且满足所有条件，并且由三式唯一确定。

</div>

<div data-mb-solution="radiative-two-factor-area-completion-proof" data-mb-for="radiative-two-factor-area-completion">

**练习 1.3 解。** 第一行从 $F_{11}=0$ 得 $F_{12}=1$。用互易得 $5F_{21}=2F_{12}=2$，故 $F_{21}=2/5$，第二行给 $F_{22}=3/5$。两方向权重均为 $2$。第二片面积更大，但它收到的互易交换权重只能是第一片的面积 $2$，故第二片余下的出射比例必须计入自见。

</div>

<div data-mb-solution="radiative-lambert-cone-fraction-proof" data-mb-for="radiative-lambert-cone-fraction">

**练习 1.4 解。** 功率比例为
$$
\frac1\pi\int_{0}^{2\pi}\!d\varphi\int_0^{\theta_0}\cos\theta\sin\theta\,d\theta
=\sin^2\theta_0 .
$$
单计立体角时没有余弦权重，比例为 $\int_0^{\theta_0}\sin\theta\,d\theta/\int_0^{\pi/2}\sin\theta\,d\theta=1-\cos\theta_0$。在 $\theta_0=\pi/3$，功率比例是 $3/4$，立体角比例只有 $1/2$。靠近法向的方向得到较大的权重。

</div>

<div data-mb-solution="radiative-symmetric-discrete-weight-repair-proof" data-mb-for="radiative-symmetric-discrete-weight-repair">

**练习 1.5 解。** 行和 $(2,3,3)$ 分别比指定面积小一，故取 $W=I+\widehat W$。逐行除以给定面积，得
$$
F=\begin{pmatrix}
1/3&1/3&1/3\\
1/4&1/4&1/2\\
1/4&1/2&1/4
\end{pmatrix}.
$$
三行各和为一，$A_iF_{ij}=W_{ij}=W_{ji}$。第一列的面积加权和为 $3/3+4/4+4/4=3=A_1$。若面片一无自见，必须有 $F_{11}=0$。这个修正却给 $F_{11}=1/3$，所以须另行调整允许的权重。

</div>

## 第二章　有效辐射与多次反射

<div data-mb-solution="radiative-two-surface-radiosity-elimination-proof" data-mb-for="radiative-two-surface-radiosity-elimination">

**练习 2.1 解。** 第一片是黑体，$J_1=12$。第二片入射为 $(12+J_2)/2$，故 $J_2=2+(12+J_2)/4$，得 $J_2=20/3$。于是 $H_1=J_2=20/3$，$H_2=(12+20/3)/2=28/3$。第一片全部吸收入射且出射为 $12$。第二片自身发射 $2$，反射量 $H_2/2=14/3$，相加为 $20/3$，与解相符。

</div>

<div data-mb-solution="radiative-open-reflector-row-loss-proof" data-mb-for="radiative-open-reflector-row-loss">

**练习 2.2 解。** 由于两片全反射，$M=F$，有 $d=(0,1/4)^{\mathsf T}$。恒等式给
$$
\mathbf 1-F^2\mathbf 1=d+Fd=(1/8,5/16)^{\mathsf T}.
$$
第一片虽然一步无耗散，却能把辐射送往第二片，故两步内两行均有正的缺量。外部贡献 $b=(0,2)^{\mathsf T}$，由 $J_1=(J_1+J_2)/2$ 得 $J_1=J_2$。再用 $J_2=J_1/2+J_2/4+2$ 得 $J_1=J_2=8$。

</div>

<div data-mb-solution="radiative-disconnected-perfect-reflectors-proof" data-mb-for="radiative-disconnected-perfect-reflectors">

**练习 2.3 解。** 前两片的方程为 $J_1=J_2$、$J_2=J_1$，第三片为 $J_3=E_3=6$。所以全部非负解为 $(c,c,6)$，其中 $c\ge0$。第一、二片构成的闭合分量没有正耗散，也到不了第三片。第三片所在分量有 $d_3=1$，其出射量可独立确定。

</div>

<div data-mb-solution="radiative-source-monotone-response-proof" data-mb-for="radiative-source-monotone-response">

**练习 2.4 解。** 线性性给增量方程
$$
\delta J_1=\tfrac12\delta J_2,\qquad
\delta J_2=\tfrac32+\tfrac14\delta J_1+\tfrac14\delta J_2 .
$$
代入第一式，得 $(1-3/8)\delta J_2=3/2$，故 $\delta J_2=12/5$、$\delta J_1=6/5$。两数均为正且小于 $3$，与输入增量向量 $(0,3)$ 的范围一致。

</div>

<div data-mb-solution="radiative-norm-tail-after-reflections-proof" data-mb-for="radiative-norm-tail-after-reflections">

**练习 2.5 解。** 对 $\ell\ge N$、$0\le j<m$，次乘性与 $\|M^j\|_\infty\le1$ 给 $\|M^{\ell m+j}b\|_\infty\le q^\ell\|b\|_\infty$。按长度为 $m$ 的块对尾项求和，
$$
\left\|\sum_{k=Nm}^{\infty}M^k b\right\|_\infty
\le m\|b\|_\infty\sum_{\ell=N}^{\infty}q^\ell
=\frac{m q^N\|b\|_\infty}{1-q}.
$$
习题 2.2 有 $q=1-\min(1/8,5/16)=7/8$，$\|b\|_\infty=2$。代入 $m=2,N=8$ 得上界 $32(7/8)^8$。

</div>

## 第三章　净辐射热流与被动结点

<div data-mb-solution="radiative-two-gray-series-resistances-proof" data-mb-for="radiative-two-gray-series-resistances">

**练习 3.1 解。** $F_{12}=1$、$W_{12}=1$，两表面阻力为 $R_{s,1}=1$、$R_{s,2}=3/2$，空间阻力为 $1$。故 $Q_1=(9-2)/(1+1+3/2)=2$、$Q_2=-2$。由 $J_i=E_i-R_{s,i}Q_i$，得 $J_1=7,J_2=5$。由 $H_i=J_i-Q_i/A_i$，得 $H_1=5,H_2=6$。第一面的出射收支为 $9/2+5/2=7$，第二面为 $2/4+(3/4)6=5$，均与 $J_i$ 相符。

</div>

<div data-mb-solution="radiative-triangle-power-energy-proof" data-mb-for="radiative-triangle-power-energy">

**练习 3.2 解。** 面积等于 $W$ 的行和，故为 $(3,4,5)$。净功率各为
$$
Q_1=1(1-2)+2(1-4)=-7,\quad
Q_2=1(2-1)+3(2-4)=-5,\quad
Q_3=2(4-1)+3(4-2)=12 .
$$
总和为零。结点内积为 $1(-7)+2(-5)+4(12)=31$。每条无向边计一次，边和为 $1(1-2)^2+2(1-4)^2+3(2-4)^2=1+18+12=31$。

</div>

<div data-mb-solution="radiative-four-node-harmonic-chain-proof" data-mb-for="radiative-four-node-harmonic-chain">

**练习 3.3 解。** 两个中间结点功率为零，所以三段从一到四的正向功率相同，记为 $Q$。每段的有效辐射差是 $Q$ 除以该段权重，则 $10=Q(1+1/2+1)$，所以 $Q=4$。第一段下降 $4$ 得 $J_2=6$，第二段下降 $2$ 得 $J_3=4$，最后一段下降 $4$，故 $J_4=0$。三段实际功率分别为 $1(10-6)=4$、$2(6-4)=4$、$1(4-0)=4$，两端净功率为 $4,-4$。

</div>

<div data-mb-solution="radiative-exterior-node-power-balance-proof" data-mb-for="radiative-exterior-node-power-balance">

**练习 3.4 解。** 由边差，
$$
Q_1=(7-2)+2(7-1)=17,\qquad
Q_2=(2-7)+(2-1)=-4,\qquad
Q_0=2(1-7)+(1-2)=-13 .
$$
内部结点的和为 $13$，正好等于外部得到的净功率 $-Q_0$。内部一、二之间互相交换的项已经在这个和中抵消。

</div>

<div data-mb-solution="radiative-passive-component-anchor-proof" data-mb-for="radiative-passive-component-anchor">

**练习 3.5 解。** 初始时结点三、四的方程只有 $J_3-J_4=0$ 及其反号，故所有非负解为 $J_3=J_4=c$，$c\ge0$。加入从一到三的边后，结点四仍给 $J_4=J_3$。结点三的新方程 $2(J_3-6)+(J_3-J_4)=0$ 遂给 $J_3=J_4=6$。结点一向这个分量的净功率是 $2(6-J_3)=0$。新增边固定了原来的任意常量，达到平衡后该支没有持续的净功率。

</div>
