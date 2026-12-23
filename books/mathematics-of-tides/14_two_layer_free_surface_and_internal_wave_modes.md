# 第十四章　双层自由面浅水的外模态与内模态

海面只起一点波纹，并不等于下面的水层界面也只动一点。如果较轻的上层水与较重的下层水之间可以相对移动，系统既有推动整个水柱的快波，也有两层几乎反向运动的慢波。这里只用两层均匀密度、平底和线性静水近似；自由面仍保留，所以慢波的海面读数不会被人为设成零。两种波速及界面、海面的比值，都能从同一个二阶矩阵里直接读出。

## 14.1 两层厚度与两个压力梯度

设静止层厚为 $H_1,H_2>0$，密度 $0<\rho_1<\rho_2$，取 $r=\rho_1/\rho_2$，重力加速度为 $g>0$。记自由面和界面的向上位移为 $\eta,\zeta$，两层厚度扰动为 $h_1=\eta-\zeta,\ h_2=\zeta$。考虑一维水平坐标 $x$，两层速度为 $u_1,u_2$。质量守恒和线性静水压给
$$
\partial_t h_i+H_i\partial_x u_i=0,\qquad
\partial_t u_1=-g\partial_x\eta,\qquad
\partial_t u_2=-g\partial_x[r\eta+(1-r)\zeta].
$$
在下层取固定高度，压力的水平扰动是 $g[\rho_1\eta+(\rho_2-\rho_1)\zeta]$：自由面增高使上覆轻水变多，界面向上则在同一几何高度增加重水、减少轻水。除以 $\rho_2$ 后才得到最后一个加速度式。

以 $v_i=H_i u_i$ 记各层流量，用列向量 $h,v$ 汇总。于是 $h_t+v_x=0,\ v_t+A h_x=0$，其中
$$
A=g\begin{pmatrix}H_1&H_1\\rH_2&H_2\end{pmatrix}.
$$

**定理 14.1（两支波速与表面读数）。** $h_{tt}=A h_{xx}$，两支模态的平方相速为
$$
c_\pm^2=\frac g2\left[H_1+H_2
\pm\sqrt{(H_1-H_2)^2+4rH_1H_2}\right].
$$
它们都严格为正，且 $c_-^2<g\min(H_1,H_2)$ 与 $c_+^2>g\max(H_1,H_2)$。在速度为 $c_\pm$ 的任一单模态中，
$$
\frac{\eta}{\zeta}=\frac{c_\pm^2}{c_\pm^2-gH_1},
$$
这里比较的是同一波的非零振幅。快模态的两层厚度同向变化，慢模态反向变化。

**证明。** 对质量方程再取时间导并代入流量方程，给一维二阶系统。特征多项式为 $\lambda^2-g(H_1+H_2)\lambda+g^2(1-r)H_1H_2$，解得公式。因 $0<r<1$，平方根大于 $|H_1-H_2|$ 且小于 $H_1+H_2$，给严格不等式。对单模态，第一行给 $c_\pm^2 h_1=gH_1(h_1+h_2)=gH_1\eta$。由 $\zeta=h_2$ 以及第一行可消出所给比值；因 $c_\pm^2\ne gH_1$，非零模态的 $h_1,h_2$ 都非零。特征方程第一行还给 $h_2/h_1=c_\pm^2/(gH_1)-1$，故两个模态的相对符号相反。

令密度相对差为 $\delta=1-r$，记约化重力 $g'=g\delta$。当 $H_i$ 固定且 $\delta\downarrow0$，用两根的和与积可得
$$
c_+^2=g(H_1+H_2)+O(\delta),\qquad
c_-^2=g'\frac{H_1H_2}{H_1+H_2}+O(\delta^2).
$$
最后一式给慢波的海面振幅远小于界面：$\eta/\zeta=-\delta H_2/(H_1+H_2)+O(\delta^2)$。这里的慢波是有自由面的真实线性模态；它与先强制 $\eta=0$ 的刚盖模型仅在适当极限下相近。

## 14.2 一张能量度量同时分开两支波

**命题 14.2（正能量与模式分解）。** 令 $W=\operatorname{diag}(\rho_1/H_1,\rho_2/H_2)$。$WA$ 对称正定，且
$$
\mathcal E=\tfrac12 v^{\mathsf T}Wv+\tfrac12 h^{\mathsf T}WA h,\qquad
\mathcal F=v^{\mathsf T}WA h
$$
满足 $\partial_t\mathcal E+\partial_x\mathcal F=0$。两支特征向量可取为 $W$ 正交归一；在这组坐标里能量拆成两个标量波的能量和。

**证明。** $WA=g\begin{pmatrix}\rho_1&\rho_1\\\rho_1&\rho_2\end{pmatrix}$，其二次型为 $g[\rho_1\eta^2+(\rho_2-\rho_1)\zeta^2]$，故为正。第一项的速度权重正是 $\rho_i H_i$。将 $h_t=-v_x$、$v_t=-Ah_x$ 代入能量导数，用 $WA$ 的对称性，合成 $-\partial_x(v^{\mathsf T}WA h)$。最后 $W^{1/2}AW^{-1/2}$ 对称，实正交对角化后还原即得到一组 $W$ 正交归一特征向量；在此基下两张能量矩阵分别为 $I$ 和 $\operatorname{diag}(c_+^2,c_-^2)$。

## 习题

<div data-mb-exercise="ch14-ex01">

**习题 14.1。** 等厚 $H_1=H_2=H$ 时，求两个平方波速和一组简单的厚度模态向量。

</div>

<div data-mb-exercise="ch14-ex02">

**习题 14.2。** 在固定密度比下，把两个静止层厚一同乘以 $s>0$。两支速度和 $\eta/\zeta$ 分别怎样变？

</div>

<div data-mb-exercise="ch14-ex03">

**习题 14.3。** 求 $r\uparrow1$ 时两支平方波速的极限。为什么此时不能继续把零速支解释为由密度差恢复的振荡波？

</div>

<div data-mb-exercise="ch14-ex04">

**习题 14.4。** 对一支向正 $x$ 行进的单模态，证明 $v=c_\pm h$（假定没有常值流量分量），并核对其能量通量等于相速乘能量。

</div>

<div data-mb-exercise="ch14-ex05">

**习题 14.5。** 取等厚且 $r=81/100$，比较两支速度和各自的自由面、界面振幅关系。

</div>
