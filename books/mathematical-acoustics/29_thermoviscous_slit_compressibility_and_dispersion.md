# 第二十九章　窄缝里的声速和衰减，为什么不能只改一个黏度参数

上一章只给一段窄缝指定轴向压力梯度，得到了截面平均速度和黏性损失。若真让一列声波在缝里向前传播，压力在变，密度和温度也在变；贴墙的空气还能与壁交换热量。于是有了两个不同的截面响应：一项决定要多大的压降才能推动空气，另一项决定同样的压力能压缩多少空气。本章把两项放进同一组平均方程，从边值问题定出正确的传播方向和衰减符号，并比较高频边界层与低频压力扩散的两种读法。

## 29.1　温度边值问题改变的是压缩响应

沿用半间距 $a$、时间因子 $e^{-\mathrm i\omega t}$ 和截面均值符号。设气体是理想气体，平衡温度 $T_0$、压力 $P_0$、密度 $\rho_0$，质量定压、定容热容为 $c_p,c_v$，比值 $\gamma=c_p/c_v>1$。热导率记为 $k_{\rm th}$，热扩散率 $\alpha=k_{\rm th}/(\rho_0 c_p)$。假定横截面内压力幅值为 $P(z)$，轴向热传导相对横向可略去，壁面保持平衡温度。写温度振幅为 $\Theta(x)$，线性焓平衡和状态方程分别为
$$
-\mathrm i\omega(\rho_0 c_p\Theta-P)=k_{\rm th}\Theta_{xx},
\qquad \Theta(\pm a)=0,\qquad
\frac{\varrho}{\rho_0}=\frac{P}{P_0}-\frac{\Theta}{T_0}.
\tag{29.1}
$$
其中 $\varrho$ 是密度扰动的幅值。焓式的第一项来自 $T ds=c_p\,dT-\rho^{-1}dp$ 的线性化；右边只保留跨缝的热通量散度，不计二次小量的黏性生热。

令 $\delta_t=\sqrt{2\alpha/\omega}$、$q_t=(1-\mathrm i)/\delta_t$，记 $f_t=\tanh(q_ta)/(q_ta)$。用与上章相同的双曲余弦解，得到
$$
\Theta=\frac{P}{\rho_0 c_p}
   \left(1-\frac{\cosh(q_t x)}{\cosh(q_t a)}\right),\qquad
\frac{\langle\varrho\rangle}{\rho_0}=C_{\rm eff}P,\qquad
C_{\rm eff}=\frac{1+(\gamma-1)f_t}{\gamma P_0}.
\tag{29.2}
$$
最后一步用了理想气体恒等式 $\rho_0 c_p T_0=\gamma P_0/(\gamma-1)$。当 $|q_t a|\ll1$，有 $f_t\to1$，等效压缩率趋于 $1/P_0$，即近似等温；当 $\delta_t/a\ll1$，外墙只冷却很薄的壁层，$f_t\to0$，截面均值趋于绝热压缩率 $1/(\gamma P_0)$。

## 29.2　从平均方程选择会衰减的平方根

用上章的 $F_v$ 定义 $\rho_{\rm eff}=\rho_0/F_v$。不漏气的固定壁面使横向质量通量的截面积分为零，故把线性连续方程在截面上平均，再用 (28.3)、(29.2)，有
$$
P_z=\mathrm i\omega\rho_{\rm eff} U,\qquad
U_z=\mathrm i\omega C_{\rm eff} P,\qquad
P_{zz}+k^2P=0,\qquad k^2=\omega^2\rho_{\rm eff} C_{\rm eff}.
\tag{29.3}
$$
对于正向波选 $P\propto e^{\mathrm i k z}$；配合原时间因子，它的相位向 $+z$ 走时要求 $\operatorname{Re}k>0$，而振幅不随路径增大则要求 $\operatorname{Im}k\ge0$。本模型能直接证明两个符号，不需要调一个负号来凑结果。

**命题 29.1（正频率下平均传播的被动分支）。** 在 $\mu,k_{\rm th},\omega>0$ 且壁面等温的平缝中，$\rho_{\rm eff}$ 与 $C_{\rm eff}$ 的实部和虚部均为正，因此 $k^2$ 在上半平面，存在唯一实部、虚部都正的平方根。

**证明。** 由 $\rho_{\rm eff}=\mathrm i Z/\omega$ 和 (28.4)，两部分确实都正。热方程可用 Dirichlet 模态把同一符号判定做得更透明：设 $L=-\alpha\,d^2/dx^2$ 的零边值本征函数在均值内积下正交归一，本征值 $\lambda_j>0$，令 $w_j$ 是常数函数 $1$ 在各本征函数上的系数模平方。由 Parseval，$w_j\ge0$ 且 $\sum_j w_j=1$。对 $\psi=\Theta/(P/(\rho_0c_p))$，方程为 $(L-\mathrm i\omega)\psi=-\mathrm i\omega\,1$，所以
$$
f_t=1-\langle\psi\rangle
=\sum_j w_j\frac{\lambda_j}{\lambda_j-\mathrm i\omega}.
$$
每个有非零权重的分式，其实部、虚部均为正；于是 $C_{\rm eff}$ 也有相同符号。两个第一象限复数的乘积虚部严格正（用 $\operatorname{Re}a\operatorname{Im}b+\operatorname{Im}a\operatorname{Re}b$），它的平方根有一支恰落在第一象限。证毕。

在约化模型内，把两种截面效应分别收进复密度和复压缩率的做法可参照 [Stinson 的原始研究](https://doi.org/10.1121/1.400379)。本章固定平缝且与外界无泄漏，并未把同样的公式当作任意管口、任意波长的精确散射解。

## 29.3　声学边界层与压力扩散是两种不同尺度

设 $c_0=\sqrt{\gamma P_0/\rho_0}$。当 $\max(\delta_v,\delta_t)/a$ 很小，两个 $f$ 型壁层项都近似为 $1/(qa)$，由 (29.3) 的平方根展开得到
$$
k=\frac{\omega}{c_0}\left[1+(1+\mathrm i)
        \frac{\delta_v+(\gamma-1)\delta_t}{4a}
        +O\!\left(\frac{(\delta_v+\delta_t)^2}{a^2}\right)\right].
\tag{29.4}
$$
因此在这一长波薄层重叠区间，$\operatorname{Im}k$ 的首项与 $\sqrt{\omega}$ 同尺度，黏性与热传导分别贡献 $\delta_v$ 和 $(\gamma-1)\delta_t$。这是相对无损传播的校正，不是宣称当 $\omega$ 任意升高时压力仍能在每个截面上取常值。

反过来，当 $\omega a^2/\nu$ 和 $\omega a^2/\alpha$ 都很小，(28.5) 给 $Z\to3\mu/a^2$、(29.2) 给 $C_{\rm eff}\to1/P_0$。于是
$$
k^2\sim\mathrm i\,\omega\,\frac{3\mu}{a^2P_0},\qquad
k\sim(1+\mathrm i)\sqrt{\frac{3\mu\omega}{2a^2P_0}} .
\tag{29.5}
$$
同样有平方根的频率量级，但这里**实部和虚部是同阶**，不是在无损声速上点缀一点损失。把近似的实阻力关系 $G=(3\mu/a^2)U$ 放回时间域的连续方程，给 $P_t=(a^2P_0/(3\mu))P_{zz}$，即压强在这个极限按扩散铺传。比较两端时，不应只看 $\sqrt\omega$ 这一项而把两种机制视为一回事。

## 习题

[查看本章题解](SOLUTIONS.md#第二十九章)

<div data-mb-exercise="ch29-ex01">

**练习 29.1（等温和绝热差一个什么因子）。** 从 (29.2) 分别取 $f_t\to1$ 与 $f_t\to0$，给出压缩率的比例。若压力振幅相同，哪个极限的平均密度扰动幅度更大？

</div>

<div data-mb-exercise="ch29-ex02">

**练习 29.2（两种边界层一样厚）。** 设 $\nu=\alpha$，且 $\gamma=7/5$。在 (29.4) 的适用范围内，总的首阶衰减相对于只保留黏性、忽略热壁层的计算是几倍？

</div>

<div data-mb-exercise="ch29-ex03">

**练习 29.3（低频衰减与间距）。** 对两个同材料平缝，在相同低频下把其中一个的 $a$ 取成另一个的一半。比较二者的压力扩散系数与首阶单位长度衰减。

</div>

<div data-mb-exercise="ch29-ex04">

**练习 29.4（一个理想热模的相位）。** 假想热响应的谱权重全落在单一 $\lambda>0$ 上，并取 $\omega=\lambda$。求该单模模型的 $f_t$ 及 $C_{\rm eff}$，核对实、虚部符号；说明为何实际平缝的常数热源一般不能只保留这一模态而称为精确解。

</div>

<div data-mb-exercise="ch29-ex05">

**练习 29.5（把外墙由等温改成绝热）。** 在温度模型 (29.1) 把边界改成 $\Theta_x(\pm a)=0$。证明 $\Theta$ 可取截面常值，求此时的 $C_{\rm eff}$，并说明黏性是否也因此消失。

</div>
