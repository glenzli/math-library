# 第十六章　光路略弯以后，一小块天区怎样改变形状

一个近似圆形的背景光源经前景透镜后，既可能整体放大，也可能只沿某个方向被拉长。前几章讨论了原有的密度图如何被投影到天空；透镜则改变了画这张图所用的光线路径。这里先给一个清楚的平直小角度模型，把光线逐段受的横向作用加起来，再区分改变面积的会聚、改变形状的剪切与只移动整块像的偏折。这样也能说清，仅凭形状为何有一份质量读不出来。

## 16.1　把受力积分一次，再把位移积分一次

采用平直背景的一小块天区，置光速为一。以共动距离 $\chi$ 为路径参数，横向坐标为 $x\in\mathbb R^2$，观察角 $\theta\in\mathbb R^2$ 无量纲。给定无量纲弱势 $\varepsilon\Phi(\chi,x)$，其中 $0\le\varepsilon\le1$；以下取 $\Phi$ 对 $x$ 光滑且足够导数有界，并在离观察者一段距离后才非零。把弱场、小角度的横向方程作为模型输入：
$$
x_\varepsilon''(\chi)=-2\varepsilon\nabla_\perp\Phi(\chi,x_\varepsilon(\chi)),
\qquad x_\varepsilon(0)=0,\quad x_\varepsilon'(0)=\theta . \tag{16.1}
$$
撇号表示对 $\chi$ 求导，$\nabla_\perp$ 只作用在横向位置。模型不从爱因斯坦方程推出；全空间、曲率背景与透镜度量的物理来历可对读 [Bartelmann 与 Schneider 的综述](https://arxiv.org/abs/astro-ph/9912508)。

**命题 16.1（Born 光路与透镜势）。** 源位于 $s>0$，把方程右端的轨道换成无偏折直线 $x=\chi\theta$。所得的源角映射为
$$
\beta_s^{\mathrm B}(\theta)=\theta-\nabla_\theta\psi_s(\theta),\qquad
\psi_s(\theta)=2\varepsilon\int_0^s
 \frac{s-\chi}{s\chi}\,\Phi(\chi,\chi\theta)\,d\chi . \tag{16.2}
$$
若 $\|\nabla_\perp\Phi\|\le B$ 且横向 Hessian 的算子范数不超过 $H$，则模型 (16.1) 的真实源角 $x_\varepsilon(s)/s$ 与 Born 源角的差至多为 $\varepsilon^2BHs^3/6$。

**证明。** 两次积分 (16.1) 可写成
$$
x_\varepsilon(s)=s\theta
 -2\varepsilon\int_0^s (s-\chi)\nabla_\perp\Phi(\chi,x_\varepsilon(\chi))\,d\chi .
$$
先换轨道再除以 $s$，并利用 $\nabla_\theta\Phi(\chi,\chi\theta)=\chi\nabla_\perp\Phi(\chi,\chi\theta)$ 就得到 (16.2)。同一积分式以 $\chi$ 作上限给 $|x_\varepsilon(\chi)-\chi\theta|\le\varepsilon B\chi^2$。把它乘梯度的 Lipschitz 常数 $H$ 后代回差式，有
$$
\left|\frac{x_\varepsilon(s)}s-\beta_s^{\mathrm B}\right|
 \le\frac{2\varepsilon^2 BH}{s}\int_0^s(s-\chi)\chi^2\,d\chi
 =\frac{\varepsilon^2 BH s^3}{6}.
$$
这条估计适用于给定模型和源距，说明第一次换轨道为何只差二阶；不是整个宇宙的模型误差估计。以下各个形变恒等式直接在 Born 映射上算，不把源角的界自动当成一条对导数的误差界。

## 16.2　同一个 Hessian 读出会聚和剪切

缩写 $\psi_s=\psi$，定义
$$
\kappa=\tfrac12(\psi_{11}+\psi_{22}),\qquad
\gamma_1=\tfrac12(\psi_{11}-\psi_{22}),\qquad \gamma_2=\psi_{12}.
$$
角下标表示对相应分量微分。$\kappa$ 称为**会聚**，$\gamma=(\gamma_1,\gamma_2)$ 称为**剪切**；前者是各向同性部分，后者记录两个横向主方向的伸缩差。于是
$$
D\beta_s^{\mathrm B}=
\begin{pmatrix}
1-\kappa-\gamma_1&-\gamma_2\\
-\gamma_2&1-\kappa+\gamma_1
\end{pmatrix},
\qquad
\det D\beta_s^{\mathrm B}=(1-\kappa)^2-\lvert\gamma\rvert^2 . \tag{16.3}
$$
两个特征值为 $1-\kappa\pm|\gamma|$。当两者都为正，局部反映射的面积倍数为 $\mu=(\det D\beta_s^{\mathrm B})^{-1}$；小形变时一阶项为 $1+2\kappa$，剪切对面积只从二阶进入。相反，即使 $\kappa=0$，$\gamma\ne0$ 也会改变小圆形状。

**推论 16.2（沿视线的会聚核）。** 在模型 (16.2) 中，
$$
\kappa_s(\theta)=\varepsilon\int_0^s
 \frac{\chi(s-\chi)}{s}\,
 \Delta_\perp\Phi(\chi,\chi\theta)\,d\chi . \tag{16.4}
$$

**证明。** 对 (16.2) 取角 Laplacian，每个角导数按链式法则带一个 $\chi$，故 $\Delta_\theta\Phi(\chi,\chi\theta)=\chi^2\Delta_\perp\Phi(\chi,\chi\theta)$；再乘 $1/2$。在固定有限区间内，可按有界导数与远离观察端的支持交换积分和导数。这里是横向 Laplacian，并不等于对同一个势直接取三维 Laplacian。若想将此式写成物质密度扰动的积分，还须单列重力方程与舍去的径向项，不能靠换个算子记号完成。

## 16.3　从剪切反读会聚，缺的是哪一块

**定理 16.3（周期小图上的 E/B 检验）。** 为了用 Fourier 级数，只在本节先将 $\psi$ 看成 $2\pi$ 周期的光滑角函数。对每个非零模 $\mathbf k=(k_1,k_2)$ 写
$$
c_{\mathbf k}=\frac{k_1^2-k_2^2}{|\mathbf k|^2},\qquad
d_{\mathbf k}=\frac{2k_1k_2}{|\mathbf k|^2}.
$$
则
$$
\widehat\gamma_1=c_{\mathbf k}\widehat\kappa,\qquad
\widehat\gamma_2=d_{\mathbf k}\widehat\kappa,\qquad
\widehat E=c_{\mathbf k}\widehat\gamma_1+d_{\mathbf k}\widehat\gamma_2=\widehat\kappa,\qquad
\widehat B=-d_{\mathbf k}\widehat\gamma_1+c_{\mathbf k}\widehat\gamma_2=0 . \tag{16.5}
$$
反过来，若光滑周期剪切的两分量平均值为零且每个非零模的 $\widehat B=0$，则它来自某个周期势，且该势唯一到常数。

**证明。** 二阶角导数的 Fourier 乘子为 $-k_i k_j$，代入三项定义得到前两个等式。因为 $c_{\mathbf k}^2+d_{\mathbf k}^2=1$，旋转后的 E/B 两式立即成立。反之取 $\widehat\psi(\mathbf k)=-2\widehat E(\mathbf k)/|\mathbf k|^2$，在零模取任意实常数；光滑剪切的系数快速衰减，构造的函数仍光滑。实函数的共轭对称也保持；再用前面计算即可复得原剪切。唯一性来自每个非零模上的这个公式。有限不周期的真实天区有边界，不能把这项周期傅里叶结论直接当作边界处理。

**例 16.4（质量片退化）。** 回到不要求周期的小天区。此时给势加 $\tfrac12 a|\theta|^2$，会聚各处增加 $a$ 而剪切不变。观测中若只测到约化剪切 $g=\gamma/(1-\kappa)$，退化还包括一个伸缩：任意 $\lambda>0$ 定义
$$
\psi_\lambda=\lambda\psi+\frac{1-\lambda}{2}|\theta|^2,\qquad
\kappa_\lambda=1-\lambda+\lambda\kappa,\qquad \gamma_\lambda=\lambda\gamma .
$$
于是 $\beta_\lambda=\lambda\beta$，且在 $1-\kappa\ne0$ 处有 $g_\lambda=g$。未知源面尺度时，两份形状读数相同；这不意味着放大率也相同，行列式会乘 $\lambda^2$。周期势的会聚平均值等于零，是本节人为选定的零模约定，不是一份来自形状观测的额外信息。

## 习题

<div data-mb-exercise="ch16-ex01">

**习题 16.1。** 设 $\Phi(\chi,x)=p(\chi)\cdot x$，其中 $p$ 光滑且离开 $\chi=0$ 才非零。直接解 (16.1)，说明 Born 源角在这个例子中是否有误差，并求该源面的会聚和剪切。

</div>

<div data-mb-exercise="ch16-ex02">

**习题 16.2。** 在视线所过的一个区域里取 $\Phi(\chi,x)=\tfrac12 b(\chi)(3x_1^2+x_2^2)$，其中 $b$ 光滑、非负且有紧支持远离观察者；可在更远的横向位置平滑截断。写出 Born 源角的两个特征倍率、会聚和剪切。哪一个横向方向使小圆在像面拉长得较多？只考虑两特征倍率都为正。

</div>

<div data-mb-exercise="ch16-ex03">

**习题 16.3。** 对周期势 $\psi(\theta)=A\cos(2\theta_1+\theta_2)$，不在最初采用 E/B 公式，先直接微分求 $\kappa,\gamma_1,\gamma_2$，再检验两 Fourier 模的 E/B。

</div>

<div data-mb-exercise="ch16-ex04">

**习题 16.4。** 在周期天区给出一个光滑零平均的剪切场，它的两分量各自都读得出来，但不可能来自周期势。用一阶 Fourier 模具体写出失败的原因，并说明这不是会聚零模的歧义。

</div>

<div data-mb-exercise="ch16-ex05">

**习题 16.5。** 在小天区取 $\kappa=1/5,\gamma_1=1/10,\gamma_2=0$，用 $\lambda=3/4$ 做质量片变换，求变换前后的会聚、剪切、约化剪切、局部面积放大率。哪个观测量能排除这两个模型中的一个？

</div>

[本章习题解答](SOLUTIONS.md#第十六章)
