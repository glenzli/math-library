# 第三章　外逸边界上的 Jeans 通量

在一个给定的球形边界上，速度很大的粒子也可能朝着行星运动。速度几乎与边界相切的粒子，即使能量足够，穿过单位面积的贡献也很小。要从局部速度分布算逃逸通量，必须同时保留运动方向、能量条件和穿过边界的径向速度。

本章规定边界外无碰撞并且只有中心力，先判定哪些向外轨道能够到达任意远处，再积分这些速度的 Maxwell 分布。最后改变角度分布但保持速率分布，用同一个积分说明单靠逃逸速度以上的粒子比例无法确定通量。

## 3.1 边界上的速度与逃逸条件

取半径 $r_b>0$ 的指定边界，作为外逸层底界。在外域 $r\ge r_b$ 假定粒子自由运动于固定中心势 $\Phi(r)=-\mu/r$，其中 $\mu>0$。设粒子从边界处以速度 $\mathbf v$ 向外出发，径向分量为 $v_r=\mathbf v\cdot\mathbf e_r>0$，其中 $\mathbf e_r$ 是单位外法向。单位质量的机械能与角动量模长分别为
$$
E=\tfrac12|\mathbf v|^2-\frac{\mu}{r_b},\qquad
\ell=|\mathbf r_b\times\mathbf v| .
$$
中心力与速度的功率等于势能变化率的相反数，所以 $E$ 守恒。力与位置向量平行，从而角动量也守恒。

**命题 3.1（向外初速度的逃逸判据）。** 其轨道能到达任意大的半径，当且仅当 $E\ge0$，等价于
$$
|\mathbf v|\ge v_e,\qquad v_e=\sqrt{2\mu/r_b}.
$$

**证明。** 沿轨道的径向速度满足
$$
\dot r^{\,2}=2E+\frac{2\mu}{r}-\frac{\ell^2}{r^2}.
$$
若 $E<0$，右边在充分大半径处为负，故轨道不能到达那里。若 $E\ge0$，将右侧乘以 $r^2$ 得到 $2E r^2+2\mu r-\ell^2$，在 $r>0$ 严格递增，且在 $r_b$ 是 $r_b^2v_r^2>0$。所以径向速度不可能在更大半径处变成零。它从正值出发，在每个闭壳 $[r_b,R]$ 上的正下界保证轨道会在有限时间内到达 $R$。取任意 $R>r_b$ 即得结论。$\square$

当 $|\mathbf v|=v_e$ 时，粒子可以到达任意大的半径，而在该极限下速度趋零。这一速度等式对应三维速度空间里的零体积集合。对连续速度分布，改用严格不等式给相同通量。

## 3.2 半空间积分与 Jeans 公式

边界出射速度取局部 Maxwell 形状
$$
f_b(\mathbf v)=\frac{n_b}{(2\pi s_b^2)^{3/2}}
  \exp\!\left(-\frac{|\mathbf v|^2}{2s_b^2}\right),
\qquad s_b^2=\frac{\vartheta_b}{m}>0 .
$$
$n_b$ 是这个完整高斯分布若延拓到所有速度时的积分值。模型只给定向外部分，允许外域缺少从无穷远返回的逃逸粒子，所以 $n_b$ 在这里是边界分布的归一化参数。这个局部边界模型不从前两章的静力气柱推断整个无碰撞区仍处处服从 Maxwell 分布。

单位时间、单位边界面积上越过外侧的粒子数由 $v_r f_b(\mathbf v)\,d^3\mathbf v$ 累加。一小段时间 $dt$ 内，以给定向外速度通过单位面积的近边界体积一阶为 $v_r\,dt$，这给出了径向速度权重。定义无量纲参数
$$
\lambda=\frac{v_e^2}{2s_b^2}=\frac{\mu}{r_b s_b^2}.
$$

**命题 3.2（Jeans 粒子通量）。** 在上述外域运动与出射分布下，离开边界且最终到达任意大半径的粒子通量为
$$
J=\int_{\{v_r>0,\ |\mathbf v|\ge v_e\}} v_r f_b(\mathbf v)\,d^3\mathbf v
=\frac{n_bs_b}{\sqrt{2\pi}}(1+\lambda)\mathrm e^{-\lambda}.
$$

**证明。** 以外法向为极轴，在速度空间写速率 $v$、极角 $\theta$ 与方位角 $\phi$。有 $v_r=v\cos\theta$、$d^3\mathbf v=v^2\sin\theta\,dv\,d\theta\,d\phi$。向外半空间对应 $0\le\theta<\pi/2$，方向积分给
$$
\int_0^{2\pi}\!d\phi\int_0^{\pi/2}\cos\theta\sin\theta\,d\theta=\pi .
$$
速率部分令 $t=v^2/(2s_b^2)$，则 $v^3\,dv=2s_b^4t\,dt$，且 $v\ge v_e$ 对应 $t\ge\lambda$。分部积分给 $\int_\lambda^\infty t\mathrm e^{-t}dt=(1+\lambda)\mathrm e^{-\lambda}$。把方向积分、速率积分和 Maxwell 常数相乘即得公式。$\square$

例如 $n_b=2$、$s_b=1$、$\mu/r_b=2$ 时，$v_e=2$，$\lambda=2$，所以 $J=6\mathrm e^{-2}/\sqrt{2\pi}$。其单位与 $n_bs_b$ 相同，即每单位面积每单位时间的粒子数。因子 $(1+\lambda)\mathrm e^{-\lambda}$ 是以穿越边界为权重后的外逸比例，规范化分母来自将速度阈值置零时的外向通量 $n_b s_b/\sqrt{2\pi}$。

## 3.3 相同速率分布能有不同通量

记 $u=\cos\theta$。将上一节的 Maxwell 形状乘以角度因子
$$
q_\varepsilon(u)=1+\varepsilon\,\frac{3u^2-1}{2},\qquad -1\le\varepsilon\le1 .
$$
因 $(3u^2-1)/2$ 取值于 $[-1/2,1]$，分布仍非负。角度因子在整个单位球面的平均值为一，因为 $\int_{-1}^1(3u^2-1)\,du=0$。因此在每一个速率上，角度积分给出的速率分布与原 Maxwell 形状相同。这个因子关于 $u$ 为偶函数，因此两个完整分布的径向平均速度也同为零。

通量的方向积分却只取 $0<u\le1$ 并乘 $u$。其比例为
$$
\frac{\int_0^1 u q_\varepsilon(u)\,du}{\int_0^1 u\,du}
=1+\frac{\varepsilon}{4}.
$$
从而给定相同逃逸能量阈值时，$\varepsilon=1$ 的出射分布产生 $5J/4$，尽管高于逃逸速度的粒子比例保持原值。这个差异来自速度方向对边界穿越的贡献。

## 练习

<div data-mb-exercise="planetary-jeans-radial-tangential-integral">

**练习 3.1.** 使用速度空间圆柱坐标 $v_r,v_\perp,\phi$ 重算 Jeans 通量，其中 $v_\perp$ 为切向速度模长。令 $x=v_r^2/(2s_b^2)$、$y=v_\perp^2/(2s_b^2)$，写出外逸区域并计算所得二维积分。

</div>

<div data-mb-exercise="planetary-jeans-radial-speed-cutoff">

**练习 3.2.** 若把门槛误设为 $v_r\ge v_e$，直接对 Maxwell 分布积分会得到多少通量？求它与正确通量之比，并在 $\lambda=2$ 检查。给一个向外且满足正确判据，却被这个径向门槛排除的速度方向。

</div>

<div data-mb-exercise="planetary-jeans-two-particle-masses">

**练习 3.3.** 固定 $\vartheta_b$、$\mu/r_b$ 和归一化参数 $n_b$，比较质量分别为 $m$ 与 $2m$ 的两组分。若轻组分的参数为 $\lambda_1>0$，求 $J_2/J_1$，并代入 $\lambda_1=1$。

</div>

<div data-mb-exercise="planetary-jeans-anisotropic-outward-flux">

**练习 3.4.** 改用角度因子 $q(u)=3u^2$ 乘在 Maxwell 分布上。证明新的完整分布仍具有原来的速率分布，求其外逸通量与各向同性通量之比。

</div>

<div data-mb-exercise="planetary-jeans-spherical-loss-rate">

**练习 3.5.** 设整个半径 $r_b$ 的边界都有同一个出射分布。求逃逸粒子总数率与逃逸质量率。对 $r_b=2$、$m=3$、$n_b=2$、$s_b=1$、$\mu/r_b=2$，计算这两个值，并写出 SI 下的单位。

</div>
