# 第二十六章　按哪一段条纹对焦，决定应补多少二次相位

镜头已有一份固定的相位偏差时，只能前后拨动焦点，不能把每个位置的相位分别修平。若以某一组条纹的反差为准，想求的是哪份二次相位能最有效地减小重叠区的相位差方差；若目标改成让像面中央亮一些，比较的又是整个瞳孔的相位。两种准则的最优位置有可算的区别。

## 26.1　有限频段评价的二次主项

设 $W$ 为[第二十四章](24_pupil_phase_variance_and_small_aberration_transfer.md)的固定非负、非零、紧支撑光瞳振幅，$\psi,Q$ 为其支撑内有界实函数。把总相位写成 $\varepsilon(\psi+bQ)$，其中 $\varepsilon$ 是统一小尺度、$b$ 是可调系数，$Q$ 表示选择好的对焦模式，例如平方半径。选择有限个具有正重叠的位移 $\boldsymbol d_i$，以及非负读数权重 $\omega_i$，$\sum_i\omega_i=1$。在第 $i$ 个重叠概率测度 $\mu_i$ 中，记
$$
     X_i(x)=\psi(x)-\psi(x+\boldsymbol d_i),\qquad
     Y_i(x)=Q(x)-Q(x+\boldsymbol d_i).
$$
以归一化 MTF 亏量的加权和作为焦点评价，
$$
     \mathcal L_\varepsilon(b)
         =\sum_i\omega_i\left(1-\frac{|H_{\varepsilon,b}(\boldsymbol d_i)|}
                                            {H_0(\boldsymbol d_i)}\right).
$$
这并不默认各种频率具有同样的噪声或同样的观测价值；若要按绝对 MTF 计亏量，可以把 $H_0$ 合进权重再归一化。

**命题 26.1（最佳焦点的方差投影）。** 定义
$$
 D=\sum_i\omega_i\operatorname{Var}_{\mu_i}X_i,\qquad
 C=\sum_i\omega_i\operatorname{Cov}_{\mu_i}(X_i,Y_i),\qquad
 A=\sum_i\omega_i\operatorname{Var}_{\mu_i}Y_i .
$$
则对有界的 $b$ 区间，
$$
                \mathcal L_\varepsilon(b)
                    =\frac{\varepsilon^2}{2}(D+2bC+b^2A)
                                     +O(\varepsilon^4)
 \tag{26.1}
$$
一致成立。当 $A>0$ 时，首项的无约束最优系数为 $b_\ast=-C/A$，最小方差和为 $D-C^2/A$。当 $A=0$ 时，所选读数对 $b$ 完全不敏感，不只是二阶不敏感。

**证明。** 用定理 24.2 处理每个相位差 $X_i+bY_i$；它们在有界 $b$ 区间上一致有界。将方差展开便得 (26.1)，完成平方得到 $A>0$ 时的结论。若 $A=0$，每个正权重频率的 $Y_i$ 都几乎处处为常数，因而改变 $b$ 只给复传递乘上一个单位模因子，其模保持。$\square$

## 26.2　小而非零的像差下，真实最优怎样靠近投影值

设 $A>0$，只在一个含 $b_\ast$ 为内点的有界闭区间内比较焦点。对充分小的非零 $\varepsilon$，每个最小点 $b_\varepsilon$ 存在且满足
$$
                             b_\varepsilon=b_\ast+O(\varepsilon^2).
 \tag{26.2}
$$
先由 (26.1) 的一致误差和最小点定义，得 $A(b_\varepsilon-b_\ast)^2\le O(\varepsilon^2)$，所以 $b_\varepsilon$ 落在区间内部。为提高误差阶，用 $Z=X_i+bY_i$、$Z'$ 为独立拷贝，写
$$
   \left|\mathbb E_{\mu_i}e^{i\varepsilon Z}\right|^2
                         =\mathbb E\cos[\varepsilon(Z-Z')].
$$
对 $b$ 求导给 $-\varepsilon\mathbb E[(Y_i-Y_i')\sin(\varepsilon(Z-Z'))]$。由 $\sin t=t+O(t^3)$，
$$
 \frac{d}{db}\left|\mathbb E e^{i\varepsilon Z}\right|^2
                   =-2\varepsilon^2\operatorname{Cov}(Y_i,Z)+O(\varepsilon^4).
$$
求导可移入期望是因为参与量统一有界。模长在这段 $b$ 上均为 $1+O(\varepsilon^2)$，尤其充分小的 $\varepsilon$ 下严格正；于是经平方根链式法则，亏量导数为
$\varepsilon^2(C+bA)+O(\varepsilon^4)$。在内点极小处令导数为零，即得 (26.2)。这结论是固定焦点搜索区间内的局部像差近似；它不要求比较会随 $\varepsilon\to0$ 无界移动的焦点。

## 26.3　同一份四次相位，按中央亮度与按条纹对焦

用无量纲瞳孔坐标，取横宽 $L$ 的均匀矩形，研究沿横轴的位移 $d\in(0,L)$。设 $\psi(x,y)=x^4$、$Q(x,y)=x^2$。重叠区内以 $u=x+d/2$ 为横坐标，$u$ 在 $[-a,a]$ 均匀，其中 $a=(L-d)/2$。相位差为
$$
           X=-4du^3-d^3u,\qquad Y=-2du .
$$
二者均值为零，故 $\operatorname{Var}Y=4d^2\mathbb E u^2$，
$\operatorname{Cov}(X,Y)=8d^2\mathbb E u^4+2d^4\mathbb E u^2$。由 $\mathbb E u^2=a^2/3$、$\mathbb E u^4=a^4/5$，以这个单频为准的最优系数为
$$
                       b_{\rm stripe}(d)
                            =-\frac{3}{10}(L-d)^2-\frac{d^2}{2}.
 \tag{26.3}
$$

若改用第二十四章的中心强度比，需减少的是整光瞳振幅分布下 $\psi+bQ$ 的方差，这对应在原横坐标 $x\in[-L/2,L/2]$ 作均匀平均。记 $a_0=L/2$，其 $\operatorname{Var}(x^2)=4a_0^4/45$、$\operatorname{Cov}(x^4,x^2)=8a_0^6/105$，所以最优系数为
$$
                        b_{\rm ctr}=-\frac{3L^2}{14}.
 \tag{26.4}
$$
举例 $d=3L/4$ 时，(26.3) 给 $-3L^2/10$，与中心强度的 $-3L^2/14$ 不同。这里光瞳都保持中心对称，比较也没有混入位置偏移；差别来自两份不同的加权方差。这里的中心读数只是像面原点的强度，若要比较全图亮度峰值，需要另外确认峰所在位置。真实相机还会受场点、波长、传感器采样及权重选择影响。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1　对焦模式里混入倾斜。** 假若在 $Q$ 上再加常数和线性相位 $c+\boldsymbol v\cdot x$，说明 $\mathcal L_\varepsilon$ 和 (26.1) 的系数为什么都不变。

</div>

<div data-mb-exercise="ch26-ex02">

**26.2　每个频率的焦距平均值。** 若所有正权位移的 $A_i=\operatorname{Var}Y_i$ 都为正，记各自首项最优值 $b_i=-\operatorname{Cov}(X_i,Y_i)/A_i$。推导联合 $b_\ast$ 的加权平均表达式；它的权重为何不是简单的 $\omega_i$？

</div>

<div data-mb-exercise="ch26-ex03">

**26.3　同一瞳孔，两种亮度评价。** 在 26.3 节取 $L=2,d=3/2$。重算 $b_{\rm stripe}$ 与 $b_{\rm ctr}$；给出在条纹准则下改用中心焦点时，二次方差和增大的量。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4　读数完全不包含焦点信息的例子。** 取矩形瞳孔和 $Q(x,y)=x^2$，但所有观测位移都沿纵轴。证明 $A=0$，并直接说明任意 $\psi$ 下 MTF 都与 $b$ 无关。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5　镜头调焦范围有限。** 取 $A>0$、$b$ 只能位于给定闭区间 $[\ell,u]$，但不假设 $b_\ast$ 在其中。证明当 $\varepsilon\to0$ 时任何精确最小点都趋向 $b_\ast$ 在该区间的截断值，并给出无需微分即可得到的误差阶。

</div>

[查看习题解答](SOLUTIONS.md#第二十六章)
