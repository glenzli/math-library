# 第十四章　平衡截断的保持稳定与能量误差界

上一章找到了衡量状态对输入输出有多重要的数字。若尾端一组数字很小，直接删去这组状态是否会使剩余模型失稳？状态虽弱，它和其它状态的耦合仍可能是消耗能量所必需的。这里先证明只在不同的平衡奇异值之间截断，就不会留下中性的自由振荡；再以原模型和简化模型的差、和各取一个能量，安排两边恰好消去未知的耦合项，于是能用删掉的数字控制任意零初态输入的输出误差。

## 14.1 不要把同一个奇异值块切开

在[第十三章](13_input_output_hankel_and_balanced_realizations.md)的平衡坐标下 $P=Q=\Sigma\succ0$，把状态分成保留分量 $x_1$ 与删除分量 $x_2$，记 $\Sigma=\operatorname{diag}(\Sigma_1,\Sigma_2)$。相应地写 $A=(A_{ij})$、$B=(B_1^{\mathsf T},B_2^{\mathsf T})^{\mathsf T}$、$C=(C_1,C_2)$。简化系统为
$$
\dot{\hat x}=A_{11}\hat x+B_1u,\qquad \hat y=C_1\hat x .
$$

**定理 14.1（保留模型的内部稳定）。** 若 $\Sigma_1,\Sigma_2$ 没有共同特征值，则 $A_{11}$ 是 Hurwitz，且简化系统的两个 Gram 矩阵都等于 $\Sigma_1$。

**证明。** 两条平衡 Lyapunov 方程的左上块给
$$
A_{11}^{\mathsf T}\Sigma_1+\Sigma_1 A_{11}=-C_1^{\mathsf T}C_1,\qquad
A_{11}\Sigma_1+\Sigma_1 A_{11}^{\mathsf T}=-B_1 B_1^{\mathsf T}.
$$
在第一个式子中代入 $A_{11}$ 的任一复特征向量，得特征值实部不正。若有 $A_{11}v=i\omega v$，则 $C_1v=0$ 且 $A_{11}^{\mathsf T}\Sigma_1v=-i\omega\Sigma_1v$。把 $\Sigma_1v$ 代入第二个式子的二次型，得 $B_1^{\mathsf T}\Sigma_1v=0$；再用该式直接乘 $\Sigma_1v$，得 $A_{11}\Sigma_1^2v=i\omega\Sigma_1^2v$。所以 $i\omega$ 的特征空间在 $\Sigma_1^2$ 下不变，可在其中选一个 $\Sigma_1^2$ 的本征向量。因 $\Sigma_1$ 正定对角，这个向量也满足 $\Sigma_1v=\tau v$，其中 $\tau>0$，从而 $B_1^{\mathsf T}v=0$。

原两条 Lyapunov 方程的左下块分别给
$$
\tau A_{12}^{\mathsf T}v+\Sigma_2A_{21}v=0,\qquad
\tau A_{21}v+\Sigma_2 A_{12}^{\mathsf T}v=0 .
$$
消去 $A_{12}^{\mathsf T}v$ 得 $(\tau^2 I-\Sigma_2^2)A_{21}v=0$。因为 $\tau$ 不在 $\Sigma_2$ 的谱中且其特征值正，前因子可逆，故 $A_{21}v=0$。这将使 $(v,0)$ 成为全系统 $A$ 的虚轴本征向量，矛盾。因此 $A_{11}$ 为 Hurwitz。左上两式加上稳定情形 Lyapunov 解的唯一性，给出两张 Gram 矩阵。

## 14.2 误差能量中的同块消去

**定理 14.2（截断误差）。** 若删去的一整块 $\Sigma_2=\sigma I$，零初态下对任意 $T>0$ 和 $u\in L^2(0,T)$，
$$
\|y-\hat y\|_{L^2(0,T)}\le 2\sigma\,\|u\|_{L^2(0,T)} .
$$
若在主奇异值的一个严格间隔处截断，删去的是若干不同的整块 $\sigma^{(1)},\ldots,\sigma^{(s)}$，则同式中的 $2\sigma$ 可换为 $2\sum_{j=1}^s\sigma^{(j)}$。这些界也适用于 $T=\infty$ 的平方可积输入。

**证明。** 单块时令
$$
z_-=(x_1-\hat x,x_2),\qquad z_+=(x_1+\hat x,x_2),\qquad
w=A_{21}\hat x+B_2u.
$$
则 $\dot z_-=Az_-+(0,w)$、$\dot z_+=Az_++2Bu-(0,w)$，输出差为 $Cz_-$。先用可观测方程：
$$
\frac{d}{dt}(z_-^{\mathsf T}\Sigma z_-)
=-\|Cz_-\|^2+2x_2^{\mathsf T}\Sigma_2 w .
$$
再将可达方程左右各乘 $\Sigma^{-1}$，并令 $q=B^{\mathsf T}\Sigma^{-1}z_+$，得到
$$
\begin{aligned}
\frac{d}{dt}(z_+^{\mathsf T}\Sigma^{-1}z_+)
&=-\|q\|^2+4q^{\mathsf T}u-2x_2^{\mathsf T}\Sigma_2^{-1}w\\
&\le 4\|u\|^2-2x_2^{\mathsf T}\Sigma_2^{-1}w .
\end{aligned}
$$
第一式加上 $\sigma^2$ 倍第二式，耦合项恰消去，因为 $\sigma^2\Sigma_2^{-1}=\Sigma_2$。复合能量非负且初值为零，积分得平方界。平方可积输入使状态在有限时间上绝对连续，所用恒等式几乎处处成立，故无需假设输入光滑。

删去多块时，从最小的完整奇异值块开始，每删一块后定理 14.1 保证剩余系统仍稳定、仍由保留的 $\Sigma$ 平衡，因此可以继续。最终模型与一次保留相同前缀的模型相同；对同一输入用输出差的三角不等式得所述和式。让 $T\to\infty$，非负平方积分递增到全时积分，得到无穷时域结论。

这约束的是零初态下的输入到输出误差，不是给任意初值的状态逐点误差，也不保证实测误差取到上界。关于平衡实现与近似的经典背景，参见 [Glover 的论文](https://doi.org/10.1080/00207178408933239)；本章不声称平衡截断给出任意指定阶次下的最优模型。

## 习题

<div data-mb-exercise="ch14-ex01">

**习题 14.1。** 取 $A=\operatorname{diag}(-1,-3)$、$B=C^{\mathsf T}=\operatorname{diag}(\sqrt2,\sqrt{3/2})$。删去第二状态，证明无穷时域的误差增益恰等于本定理上界。提示：在第二路施加持续时间越来越长的常输入。

</div>

<div data-mb-exercise="ch14-ex02">

**习题 14.2。** 取 $A=\begin{pmatrix}0&1\\-1&-1\end{pmatrix}$、$B=(0,\sqrt2)^{\mathsf T}$、$C=(0,\sqrt2)$。核对平衡 Gram 矩阵及截断后保留第一状态的自由演化。解释为什么它没有违反定理 14.1。

</div>

<div data-mb-exercise="ch14-ex03">

**习题 14.3。** 设若干独立标量通道已平衡，其中要删除的两个都具有奇异值 $\sigma$。说明这两项一块删除的上界为什么不是 $4\sigma$；若其中至少一个非零标量通道按习题 14.1 的方式观测，能否达到相应增益上确界？

</div>

<div data-mb-exercise="ch14-ex04">

**习题 14.4。** 单块截断时若原模型初态为 $(v_0,w_0)$，简化模型初态为 $v_0$，从证明推出允许非零初态的误差能量上界。

</div>

<div data-mb-exercise="ch14-ex05">

**习题 14.5。** 平衡奇异值为 $5,2,0.4,0.4,0.1$，希望只用定理保证误差增益不超过 $1.01$。在不切开重块的条件下，最小保留阶数是多少？

</div>
