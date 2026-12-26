# 习题解答

## 第一章　Bloch 球与三轴概率的逆映射

<div data-mb-solution="qubit-bloch-complex-density-proof" data-mb-for="qubit-bloch-complex-density">

**练习 1.1 解。** 左上、右下之差给 $r_z=1/2$。由右上元等于 $(r_x-\mathrm i r_y)/2$，得 $r_x=r_y=1/2$。因此 $|r|=\sqrt3/2$，两个特征值为 $1/2\pm\sqrt3/4$。三个正结果概率都等于 $(1+1/2)/2=3/4$。

</div>

<div data-mb-solution="qubit-bloch-oblique-axis-proof" data-mb-for="qubit-bloch-oblique-axis">

**练习 1.2 解。** 方向投影为 $a\cdot r=(1/2+1/2+0)/\sqrt3=1/\sqrt3$。因此 $p_{a,\pm}=(1\pm1/\sqrt3)/2$。观测量 $a\cdot\sigma$ 的结果为 $\pm1$，故期望为 $p_{a,+}-p_{a,-}=1/\sqrt3$。

</div>

<div data-mb-solution="qubit-bloch-missing-axis-fiber-proof" data-mb-for="qubit-bloch-missing-axis-fiber">

**练习 1.3 解。** 由两轴数据，$r_x=r_y=1/2$。物理约束是 $1/4+1/4+r_z^2\le1$，故 $r_z\in[-1/\sqrt2,1/\sqrt2]$。相应的 $p_{z,+}$ 取区间
$$
\left[\tfrac12(1-1/\sqrt2),\,\tfrac12(1+1/\sqrt2)\right].
$$
恰在 $r_z=\pm1/\sqrt2$ 时态的 Bloch 向量模长为一，因此允许区间的两个端点都是纯态，其余都是混态。

</div>

<div data-mb-solution="qubit-bloch-nonorthogonal-inversion-proof" data-mb-for="qubit-bloch-nonorthogonal-inversion">

**练习 1.4 解。** 第一、二次给 $r_x=1/2,r_y=0$。第三次给 $(r_x+r_z)/\sqrt2=0$，所以 $r_z=-1/2$。对应矩阵是
$$
\rho=\begin{pmatrix}1/4&1/4\\1/4&3/4\end{pmatrix}.
$$
其 Bloch 向量模长为 $1/\sqrt2$，在球内。三个方向张成全空间，因为从第三轴乘以 $\sqrt2$ 再减去第一轴即可得 $e_z$，所以正交不是可辨识的必要条件。

</div>

<div data-mb-solution="qubit-bloch-incompatible-triple-proof" data-mb-for="qubit-bloch-incompatible-triple">

**练习 1.5 解。** 第一组给 $r=(1,1,0)$、$|r|=\sqrt2$，最小特征值 $(1-\sqrt2)/2<0$，故不来自物理态。第二组给 $r=(1/2,1/2,1/2)$、$|r|=\sqrt3/2$，最小特征值 $(2-\sqrt3)/4>0$，故相容于球内态。

</div>

## 第二章　有限样本估计与带权投影

<div data-mb-solution="qubit-shot-three-axis-error-proof" data-mb-for="qubit-shot-three-axis-error">

**练习 2.1 解。** 三轴方差分别为 $(1-1/4)/12=1/16$、$1/16$、$(1-0)/4=1/4$。估计无偏，故 Bloch 向量均方误差等于三者之和 $3/8$。矩阵的 Frobenius 均方误差是这个数的一半，为 $3/16$。

</div>

<div data-mb-solution="qubit-shot-two-trials-per-axis-proof" data-mb-for="qubit-shot-two-trials-per-axis">

**练习 2.2 解。** 每个轴的估计是 $0$ 的概率为 $1/2$，是 $1$ 或 $-1$ 的概率各为 $1/4$。设 $K$ 是非零估计坐标数，则 $K$ 是参数 $(3,1/2)$ 的二项变量，且 $|\widehat r|^2=K$。球外条件是 $K\ge2$，概率为 $(3+1)/8=1/2$。原始均方误差为 $\mathbb E K=3/2$。等权投影后，模长平方是 $\min(K,1)$，所以对真实 $r=0$ 的均方误差为 $\Pr(K\ge1)=1-1/8=7/8$。

</div>

<div data-mb-solution="qubit-shot-projection-bias-proof" data-mb-for="qubit-shot-projection-bias">

**练习 2.3 解。** $z$ 轴确定给正结果，$x,y$ 轴的符号各自在 $\pm1$ 中等概率，故 $\widehat r=(Y_x,Y_y,1)$，模长恒为 $\sqrt3$。等权投影将它除以 $\sqrt3$，期望变成 $(0,0,1/\sqrt3)$。此向量与真实纯态 $(0,0,1)$ 不等，所以在这组数据模型下投影估计有偏。

</div>

<div data-mb-solution="qubit-shot-weighted-projection-risk-proof" data-mb-for="qubit-shot-weighted-projection-risk">

**练习 2.4 解。** 记 $W=\operatorname{diag}(w_i)$，$\|u\|_W^2=u^{\mathsf T}Wu$。若 $\widehat r$ 在球内，$s^*=\widehat r$，两侧相等。若在球外，则 $W(\widehat r-s^*)=\lambda s^*$ 且 $|s^*|=1$。展开
$$
\|\widehat r-r\|_W^2
=\|s^*-r\|_W^2+\|\widehat r-s^*\|_W^2
  +2\lambda\,s^*\cdot(s^*-r).
$$
因为 $r$ 在单位球内，最后的内积是 $1-s^*\cdot r\ge0$。其余新增项也非负，故结论对每一份频数均成立。

</div>

<div data-mb-solution="qubit-shot-likelihood-tangent-counterexample-proof" data-mb-for="qubit-shot-likelihood-tangent-counterexample">

**练习 2.5 解。** 线性估计为 $\widehat r=(1,1/2,0)$，模长 $\sqrt5/2>1$，故等权平方损失的解为 $s^*=(2/\sqrt5,1/\sqrt5,0)$。三个候选坐标都严格介于 $-1$ 与 $1$，所以似然在邻域内可微。对于前两个非零坐标，
$$
\frac{\partial_{s_i}\ell(s^*)}{s_i^*}
=\frac{4(\sqrt5/2-1)}{1-(s_i^*)^2}.
$$
两分母分别是 $1/5$ 与 $4/5$，故两比例不同，梯度不是 $s^*$ 的倍数。它有非零球面切向分量，沿该方向在球面上可提高似然，因此 $s^*$ 不是最大似然估计。

</div>

## 第三章　四面体 POVM、可行概率与协方差

<div data-mb-solution="qubit-tetra-inverse-probabilities-proof" data-mb-for="qubit-tetra-inverse-probabilities">

**练习 3.1 解。** 前两个顶点的 $x$ 坐标同为正，后两个同为负，各对的另外两个坐标在加权后都相消。因此 $r_x=3(3/8+3/8-1/8-1/8)/\sqrt3=\sqrt3/2$，$r_y=r_z=0$。矩阵为
$$
\rho=\begin{pmatrix}1/2&\sqrt3/4\\ \sqrt3/4&1/2\end{pmatrix}.
$$
$|r|=\sqrt3/2<1$，所以它是物理混态。概率平方和也给 $(9+9+1+1)/64=5/16<1/3$。

</div>

<div data-mb-solution="qubit-tetra-probability-boundary-proof" data-mb-for="qubit-tetra-probability-boundary">

**练习 3.2 解。** 对任意 $i$，另外三个实坐标和为 $1-p_i$，由 Cauchy–Schwarz 不等式，
$$
\frac13\ge\sum_jp_j^2\ge p_i^2+\frac{(1-p_i)^2}{3}.
$$
化简给 $4p_i^2-2p_i\le0$，故 $0\le p_i\le1/2$。当 $p_i=0$ 或 $1/2$，后一不等式必须取等号，故其余三坐标相等。$p_i=0$ 时其余都是 $1/3$，逆映射给 $r=\sum_{j\ne i}v_j=-v_i$。$p_i=1/2$ 时其余都是 $1/6$，逆映射给 $r=3((1/2)v_i-(1/6)v_i)=v_i$。

</div>

<div data-mb-solution="qubit-tetra-three-draws-physical-probability-proof" data-mb-for="qubit-tetra-three-draws-physical-probability">

**练习 3.3 解。** 三次结果都不同则观察频率由三个 $1/3$ 和一个零构成，平方和是 $1/3$，恰对应纯态。若有两次结果相同，平方和至少为 $(2/3)^2+(1/3)^2=5/9>1/3$，所以球外。完全混态下四标签等概率，共有 $4^3$ 个等概率有序序列。全异的有 $4\cdot3\cdot2$ 个，概率为 $24/64=3/8$。在物理情形中，反演态是未出现标签所对应顶点的反向纯态。

</div>

<div data-mb-solution="qubit-tetra-pure-vertex-covariance-proof" data-mb-for="qubit-tetra-pure-vertex-covariance">

**练习 3.4 解。** $r=v_1$ 给 $p_1=1/2$，另三项为 $1/6$，故
$$
\sum_i p_i v_i v_i^{\mathsf T}
=\tfrac16\left(\sum_i v_i v_i^{\mathsf T}\right)+\tfrac13v_1v_1^{\mathsf T}
=\tfrac29 I_3+\tfrac13v_1v_1^{\mathsf T}.
$$
由协方差公式，
$$
\operatorname{Cov}(\widehat r)=\frac{2I_3+2v_1v_1^{\mathsf T}}{N}.
$$
沿 $v_1$ 的方差为 $4/N$，沿每个单位正交方向的方差为 $2/N$，总和 $8/N$ 与 $(9-|r|^2)/N$ 一致。

</div>

<div data-mb-solution="qubit-tetra-equal-budget-raw-risk-proof" data-mb-for="qubit-tetra-equal-budget-raw-risk">

**练习 3.5 解。** 四面体方案的均方误差为 $(9-|r|^2)/N$。三轴每轴有 $N/3$ 次，故总误差为
$$
\sum_i\frac{1-r_i^2}{N/3}=\frac{9-3|r|^2}{N}.
$$
前者减后者为 $2|r|^2/N$，所以两者只在完全混态 $r=0$ 时相等。此比较固定了样本分配和所用的原始线性估计，得到的是这两种估计的欧氏平方风险。

</div>
