# 第三章　电感与电容交换的能量怎样从端口计算

一只已带电的电容接入电感回路后，电容电压可以经过零，电流却不会同时为零。此刻能量主要存于电感，随后反向电流又把电容充起来。串联电阻能逐步取走这部分能量，外部电压也能从同一个回路补进去。为核对输入、耗散和储能的符号，先把电感电流的方向与前两章的结点方程对齐。

## 3.1　结点电压与电感电流共同演化

沿用第二章的零定势边界。令 $v\in\mathbb R^n$ 为待求结点电压，单位 V。另有 $m\ge1$ 条含电感的定向支路，支路电流 $i\in\mathbb R^m$ 按各自方向计正，单位 A。记这些支路的关联矩阵在待求行上的限制为 $D_L\in\mathbb R^{n\times m}$。电感矩阵 $L$ 为对角正定矩阵，单位 H，各支路可带有串联电阻矩阵 $R\succeq0$，为对角矩阵，单位 Ω。其余电容和电阻支路仍给出第二章的 $C\succ0$ 与 $G\succeq0$。

外部结点注流为 $j$，单位 A。电感支路可有沿其正向推动电流的理想电动势 $u$，单位 V。取电感压降为 $L\dot i$，串联电阻压降为 $Ri$，并从两者之和中减去同向电动势。这样，支路实际的结点势差为 $L\dot i+Ri-u$，Kirchhoff 方程是

$$
C\dot v+Gv+D_Li=j,\qquad L\dot i+Ri=D_L^{\mathsf T}v+u.
$$

结点方程的各项以 A 计，电感支路方程的各项以 V 计。若 $j,u$ 连续，这是一组有唯一解的常系数线性常微分方程。确实，$C,L$ 可逆，故对状态 $z=(v,i)$ 能写成 $\dot z=Az+h(t)$，其中 $h$ 连续。乘以 $e^{-tA}$ 后积分给出唯一解，任意有限时段上积分都存在。

**命题 3.1（电路端口的储能恒等式）。** 在上述模型中，定义以 J 计的总储能

$$
E(v,i)=\tfrac12 v^{\mathsf T}Cv+\tfrac12 i^{\mathsf T}Li.
$$

沿任意解有

$$
\frac{\mathrm dE}{\mathrm dt}
=v^{\mathsf T}j+i^{\mathsf T}u-v^{\mathsf T}Gv-i^{\mathsf T}Ri.
$$

从而任意时间段的储能增加量至多为注流与电动势端口交付的总功。

**证明。** 将两条状态方程分别左乘 $v^{\mathsf T}$ 和 $i^{\mathsf T}$ 并相加。由于 $C,L$ 对称，左端的微分项是 $\mathrm dE/\mathrm dt$。右端出现的两项 $-v^{\mathsf T}D_Li$ 与 $i^{\mathsf T}D_L^{\mathsf T}v$ 相抵。剩余两项耗散都非负，因此积分给出所述功率不等式。以这个非负储能满足功率不等式，正是本章使用的端口无源性。证毕。

## 3.2　串联 RLC 的三种阻尼

单回路的串联 RLC 可以用一个结点来写。它通过电容 $c>0$ 接参考点，电感与电阻所在的支路朝向这个结点，因此 $D_L=-1$，且该结点没有直接的注流和电阻支路。记标量电感为 $\ell>0$、串联电阻为 $r\ge0$。令 $q=cv$ 为电容电荷，单位库仑。由前一节的两个方程得到

$$
\dot q=i,\qquad \ell\dot i+ri+q/c=u,
\qquad E=\frac{q^2}{2c}+\frac{\ell i^2}{2}.
$$

所以 $\dot E=ui-ri^2$。把自由响应的时间改写为 $\theta=t/\tau$，其中 $\tau=\sqrt{\ell c}$ 以 s 计。定义无量纲阻尼比 $\zeta=\frac r2\sqrt{c/\ell}$，令 $Q(\theta)=q(\tau\theta)$。在 $u=0$ 时，方程化为 $Q''+2\zeta Q'+Q=0$，导数在这里相对于 $\theta$。

**定理 3.2（串联回路的自由响应）。** 在 $c,\ell>0,r\ge0$ 的条件下，$r>0$ 当且仅当所有自由响应的 $(q,i)$ 都指数趋于零。自由响应分别具有以下形式，其中 $a,b$ 由初值决定，单位为库仑。

- 若 $0\le\zeta<1$，写 $\beta=\sqrt{1-\zeta^2}$，则 $Q(\theta)=e^{-\zeta\theta}(a\cos(\beta\theta)+b\sin(\beta\theta))$。
- 若 $\zeta=1$，则 $Q(\theta)=(a+b\theta)e^{-\theta}$。
- 若 $\zeta>1$，写 $\lambda_\pm=-\zeta\pm\sqrt{\zeta^2-1}$，则 $Q(\theta)=a e^{\lambda_+\theta}+b e^{\lambda_-\theta}$。

**证明。** 将形式 $e^{\lambda\theta}$ 代入，得特征方程 $\lambda^2+2\zeta\lambda+1=0$。在每种情况下可直接对列出的两个基函数求导，验证都满足方程。把它们分别在零点的函数值和导数作为两列，其行列式在三种情况下分别为 $\beta$、$1$ 和 $\lambda_--\lambda_+$，均非零。因此任意数据 $(q(0),\tau i(0))$ 都唯一决定 $a,b$。若 $0<\zeta<1$，振荡因子及其导数有界，指数因子衰减。临界情形中的 $\theta e^{-\theta}$ 与其导数有指数上界，例如 $\theta e^{-\theta/2}$ 有有限最大值。过阻尼的两个根均严格为负。由 $i=Q'/\tau$，这些情形下电荷和电流一同指数衰减。若 $\zeta=0$，取 $a\ne0,b=0$，电荷为 $a\cos\theta$，不趋零。由于 $\zeta>0$ 等价于 $r>0$，结论成立。证毕。

**例 3.3（临界阻尼从静止释放）。** 取 $\ell=1\,\mathrm H$、$c=1\,\mathrm F$、$r=2\,\Omega$，则 $\tau=1\,\mathrm s$、$\zeta=1$。从初始电荷 $q_0=1\,\mathrm{mC}$、初始电流零出发，令 $\theta=t/\tau$，解是

$$
q(t)=q_0(1+\theta)e^{-\theta},\qquad i(t)=-\frac{q_0}{\tau}\theta e^{-\theta}.
$$

初始储能为正，而初始的 $\dot E$ 为零，因为当时 $i=0$。随后电流出现，$\dot E=-ri^2$ 才严格为负。仅用这一储能函数，不能在所有状态上给出形如 $\dot E\le-\alpha E$、$\alpha>0$ 的逐时刻严格界，定理 3.2 则直接说明整个自由响应会衰减。

## 3.3　端口传到频域会保留哪条不等式

令复数 $s$ 以 $\mathrm s^{-1}$ 计。对形式为 $e^{st}$ 的信号，令 $\widehat v,\widehat i,\widehat j,\widehat u$ 为对应的复振幅，物理单位与原变量一致，星号表示复共轭转置。微分在该信号上等于乘 $s$，所以方程变为

$$
(sC+G)\widehat v+D_L\widehat i=\widehat j,qquad
(sL+R)\widehat i-D_L^{\mathsf T}\widehat v=\widehat u.
$$

**命题 3.4（开右半平面的端口功率）。** 若 $\operatorname{Re}s>0$，则对每组复端口输入 $(\widehat j,\widehat u)$，上述方程唯一确定 $(\widehat v,\widehat i)$，并有

$$
\begin{aligned}
\operatorname{Re}(\widehat v^*\widehat j+\widehat i^*\widehat u)
={}&(\operatorname{Re}s)(\widehat v^*C\widehat v+\widehat i^*L\widehat i)\\
&+\widehat v^*G\widehat v+\widehat i^*R\widehat i\ge0 .
\end{aligned}
$$

若输入非零，不等式为严格不等式。

**证明。** 分别左乘 $\widehat v^*$ 和 $\widehat i^*$ 并相加，取实部。交叉两项是一个复数与其共轭的差，实部为零。实对称矩阵的二次型作用到复向量时等于其实部和虚部的两份实二次型之和，所以 $C,L$ 的项严格控制非零状态。若输入为零，等式迫使 $\widehat v=\widehat i=0$，这说明有限维方阵的核为零，因而可逆。输入非零时，解不能为零，功率严格为正。证毕。

对串联回路，$s\ne0$ 时 $s\widehat q=\widehat i$，故端口阻抗为

$$
Z(s)=r+\ell s+\frac1{cs},\qquad \widehat u=Z(s)\widehat i.
$$

该阻抗以 Ω 计，并在 $\operatorname{Re}s>0$ 上满足 $\operatorname{Re}Z(s)=r+\ell\operatorname{Re}s+(\operatorname{Re}s)/(c|s|^2)>0$。这个实系数有理函数在开右半平面无极点，且实部为正，因而是正实的。对于 $\omega>0$ 的正弦稳态，取 $s=\mathrm i\omega$。若 $r>0$，则 $Z(\mathrm i\omega)$ 的实部为 $r$，方程给出唯一的电流振幅，任意初态的暂态部分由定理 3.2 衰减。若复振幅以峰值为准，则周期平均输入功率为 $\tfrac12\operatorname{Re}(\overline{\widehat u}\widehat i)=\tfrac r2|\widehat i|^2$。这个等式来自两实部相乘后在一个周期上取平均，二倍频项的平均为零。

**反例 3.5（无损共振使虚轴上的阻抗为零）。** 若 $r=0$，取 $\omega_0=1/\sqrt{\ell c}$，则

$$
Z(\mathrm i\omega_0)=\mathrm i\ell\omega_0-\frac{\mathrm i}{c\omega_0}=0.
$$

此时非零的正弦电压振幅无法对应同频的有限电流振幅。自由回路从 $q(0)\ne0,i(0)=0$ 出发时也会持续振荡，$E$ 恒定。时域仍满足端口无源性，命题 3.4 的开右半平面唯一性仍成立。若要把频率方程直接放到虚轴上，需要单独检查损耗与可能的共振点。

## 习题

<div data-mb-exercise="plc-03-ex01">

**练习 3.1（电感支路反向）。** 将部分含电感的支路同时反向，给出 $D_L,i,u$ 的变化。利用 $L,R$ 都是对角矩阵，验证两条电路方程在新记号下仍成立，并检查储能与输入功率是否改变。

</div>

<div data-mb-exercise="plc-03-ex02">

**练习 3.2（用数值区分三类阻尼）。** 取 $\ell=1\,\mathrm H,c=1\,\mathrm F$，分别令 $r=1,2,3\,\Omega$。计算三种阻尼比和以 $\mathrm s^{-1}$ 计的自由响应特征根，并说明哪一种是临界阻尼。

</div>

<div data-mb-exercise="plc-03-ex03">

**练习 3.3（同一幅值在两个频率上的功率）。** 取 $\ell=1\,\mathrm H,c=1\,\mathrm F,r=2\,\Omega$，正弦驱动的电压峰值为 $1/5\,\mathrm V$。分别在 $\omega=1\,\mathrm s^{-1}$ 与 $2\,\mathrm s^{-1}$ 计算阻抗、电流峰值和周期平均输入功率。

</div>

<div data-mb-exercise="plc-03-ex04">

**练习 3.4（无损回路在共振处的实际轨迹）。** 设 $r=0$、$q(0)=i(0)=0$，令 $u(t)=U_0\cos(t/\tau)$，其中 $U_0\ne0$、$\tau=\sqrt{\ell c}$。用 $\theta=t/\tau$ 和无量纲电荷 $Q=q/(cU_0)$ 求 $q(t),i(t)$，并证明电流可以无界。说明这与命题 3.1 的功率界如何相容。

</div>

<div data-mb-exercise="plc-03-ex05">

**练习 3.5（虚轴上的可逆性）。** 在命题 3.4 的矩阵模型中，设 $G\succ0$、$R\succeq0$。证明对每个实数 $\omega\ne0$，取 $s=\mathrm i\omega$ 时频率方程仍然可逆。再给出 $G=R=0$ 时，在某个非零频率上的非零齐次振幅。

</div>
