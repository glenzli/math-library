# 第五十四章　紧双曲三维流形的热迹怎样在高斯尾项中记录闭测地线的长度

上一章求出无限双曲三维空间的准确热核。若把该空间按一个离散等距群识别为紧流形，就可以将热核沿群轨道求和，随后把热迹重排为对应群共轭类的积分。每个非平凡共轭类都与一条闭测地线相关，而其轨道积分可以利用测地轴附近的柱坐标精确化简。值得逐步弄清的是原始轨道与多次绕行应分别在哪里出现：它们的区别决定了热迹恢复的是何种长度数据，而不仅是无权的长度列表。

## 54.1 从无限空间热核得到商空间热核

设 $M=\Gamma\backslash\mathbb H^3$ 为紧致定向双曲三维流形，$\Gamma$ 为自由、真不连续作用的保向等距群。任两点 $\bar x,\bar y\in M$ 选取提升 $x,y\in\mathbb H^3$。定义

$$
 K_t^M(\bar x,\bar y)=
       \sum_{\gamma\in\Gamma}K_t(d(x,\gamma y)).
 \tag{54.1}
$$

这里 $K_t$ 是 (53.4)。因群作用为等距，选择不同提升仅重排和式。为核对收敛，先注意紧商的注入半径有正下界，所以同一轨道点之间具有统一正最小间距。以一个固定小半径在各轨道点取互不相交的球，如果 $d(x,\gamma y)\le R$，这些球全包含在半径 $R+\epsilon$ 的双曲球中。由 (53.1)，双曲球的体积至多为常数倍的 $e^{2R}$（$R\ge1$）。因此相应轨道计数 $O(e^{2R})$，而 (53.4) 的距离 Gaussian 因子远快于这个指数增长；在 $t$ 远离零的紧时间区间内求和一致收敛。热核的时间和空间局部导数同样有 Gaussian 衰减乘至多指数因子的界（由显式公式及 $\nabla^2r=\coth r(g-dr^2)$ 的递推微分得到，且近对角处核光滑），故可逐项求导。

对商上的连续初值 $\psi$，将其提升为有界周期函数 $\widetilde\psi$，在一个基本域 $D$ 上积分 (54.1)，逐项变量替换并用 $D$ 的平移铺满 $\mathbb H^3$，得

$$
 \int_M K_t^M(\bar x,\bar y)\psi(\bar y)\,d\bar y
   =\int_{\mathbb H^3}K_t(d(x,y))\widetilde\psi(y)\,dy.
$$

因此初值性质和热方程来自上一章，由紧流形上的唯一性可知 (54.1) 正是商上的热核。

热迹 $\Theta_M(t)=\operatorname{Tr}(e^{t\Delta_M})=\int_M K_t^M(\bar x,\bar x)\,d\bar x$。将恒等元素分开，得到

$$
 \Theta_M(t)=\frac{|M|e^{-t}}{(4\pi t)^{3/2}}
       +\sum_{\gamma\ne1}\int_D K_t(d(x,\gamma x))\,dx.
 \tag{54.2}
$$

所有求和项非负，所以可以用 Tonelli 定理合法重排。

## 54.2 测地轴、共轭类和中央化子

紧商无固定点且有统一正注入半径，非平凡 $\gamma$ 的位移下确界严格为正。为理解几何形式，可使用三维双曲上半空间的保向等距群在无穷远球面上的 Möbius 作用：非恒等 Möbius 变换若只有一个固定点，适当共轭后为平移，延伸到上半空间时位移在高度趋无穷时趋零；若有两个固定点，可把它们移到 $0,\infty$，变换成为 $z\mapsto az$（$a\ne0$），若 $|a|=1$ 则固定整个竖直测地轴。上述两种情况均被正位移下界排除。于是每个非恒等元素有唯一不变测地轴、正平移长度 $\ell_\gamma>0$，并伴随绕轴角 $\alpha_\gamma$（模 $2\pi$）。这样的元素称作轴向螺旋型等距。

中央化子 $\Gamma_\gamma=\{\eta\in\Gamma:\eta\gamma=\gamma\eta\}$ 必保持 $\gamma$ 的唯一轴及其正向平移方向（反向会把非零平移改成相反）。它由轴向实平移和圆周旋转组成。映射到轴向有符号平移量的核必为平移零且绕轴旋转的元素，它固定轴，故核平凡。并且平移像在 $\mathbb R$ 中为离散子群：若存在不同元素轴向平移量趋零，则其作用于轴上一点的轨道没有最小间距，与真不连续作用矛盾。故 $\Gamma_\gamma$ 为无限循环群，有正平移长度 $\ell_{\gamma,0}$ 的原始生成元，而 $\ell_\gamma=k\ell_{\gamma,0}$ 对某整数 $k\ge1$ 成立（正向以 $\gamma$ 为准）。

现在对 $\gamma$ 的共轭类求和。以右陪集代表写该类为 $\eta^{-1}\gamma\eta$（$\eta$ 遍历 $\Gamma_\gamma\backslash\Gamma$），积分变量变换 $z=\eta x$，便将该类贡献合成

$$
 I_\gamma(t)=\int_{\Gamma_\gamma\backslash\mathbb H^3}
                      K_t(d(x,\gamma x))\,dx.
 \tag{54.3}
$$

因为各 $\eta D$ 正好合成中央化子作用的基本域（忽略零测边界），这里不是再除以共轭类大小，而是将许多原基本域的积分展开。

## 54.3 测地轴周围的柱坐标

选轴向参数 $z$、到轴的垂距 $\rho$、绕轴角 $\theta$。在双曲面模型中可用坐标

$$
 X=(\cosh\rho\cosh z,\ \cosh\rho\sinh z,\
       \sinh\rho\cos\theta,\ \sinh\rho\sin\theta)
$$

及 Lorentz 内积 $\langle X,Y\rangle_L=-X_0Y_0+X_1Y_1+X_2Y_2+X_3Y_3$，满足 $\cosh d(X,Y)=-\langle X,Y\rangle_L$。直接对坐标微分得到度量和体积

$$
 g=d\rho^2+\cosh^2\rho\,dz^2+\sinh^2\rho\,d\theta^2,\qquad
 dx=\sinh\rho\cosh\rho\,d\rho\,dz\,d\theta.
 \tag{54.4}
$$

$\gamma$ 作用为 $(\rho,z,\theta)\mapsto(\rho,z+\ell,\theta+\alpha)$；写 $\ell=\ell_\gamma,\alpha=\alpha_\gamma$。两点距离 $s$ 通过 Lorentz 内积计算为

$$
 \cosh s=\cosh^2\rho\cosh\ell-\sinh^2\rho\cos\alpha
        =\cosh\ell+D_\gamma\sinh^2\rho,\qquad
 D_\gamma=\cosh\ell-\cos\alpha>0 .
 \tag{54.5}
$$

因此 $s(\rho)$ 从 $\ell$ 单调增至无穷，而

$$
 \sinh s\,ds=2D_\gamma\sinh\rho\cosh\rho\,d\rho.
 \tag{54.6}
$$

中央化子的生成元可能同时旋转，但 $0\le z<\ell_{\gamma,0},\ 0\le\theta<2\pi,\ \rho\ge0$ 仍可作为柱坐标基本域（边界按螺旋作用识别）。被积函数只依赖 $\rho$，故用 (54.6) 替换距离变量：

$$
 \begin{aligned}
 I_\gamma(t)
 &=2\pi\ell_{\gamma,0}
       \int_0^\infty K_t(s(\rho))\sinh\rho\cosh\rho\,d\rho\\
 &=\frac{\pi\ell_{\gamma,0}}{D_\gamma}
       \int_\ell^\infty K_t(s)\sinh s\,ds .
 \end{aligned}
$$

代入热核 (53.4)，使用 $\int_\ell^\infty s e^{-s^2/(4t)}ds=2t e^{-\ell^2/(4t)}$，整理得到

$$
 \boxed{I_\gamma(t)=\frac{\ell_{\gamma,0}}{2(\cosh\ell_\gamma-\cos\alpha_\gamma)}
             \frac{e^{-t-\ell_\gamma^2/(4t)}}{\sqrt{4\pi t}}.}
 \tag{54.7}
$$

公式中的原始长度来自中央化子基本域的轴向长度，而指数中出现的是本次群元素对应闭测地线的完整长度。

## 54.4 精确热迹恒等式

将每个非平凡共轭类的贡献代回 (54.2)。

**定理 54.1（三维紧双曲商的热迹）。** 在上述紧致、定向、自由等距作用假设下，

$$
 \boxed{\Theta_M(t)=\frac{|M|e^{-t}}{(4\pi t)^{3/2}}+
 \frac{e^{-t}}{\sqrt{4\pi t}}
 \sum_{[\gamma]\ne[1]}
 \frac{\ell_{\gamma,0}\,e^{-\ell_\gamma^2/(4t)}}
      {2(\cosh\ell_\gamma-\cos\alpha_\gamma)}.}
 \tag{54.8}
$$

**证明。** 将 (54.7) 代入 (54.3)，使用 Tonelli 把 (54.2) 的非负群元素积分按共轭类重排；恒等项恰为体积乘对角线值 (53.7)，因此得 (54.8)。证毕。

求和是对所有非恒等的群共轭类；不额外将逆元素对应的定向轨道配成一项。若改为非定向闭测地线计数，需另对重数作相应处理，不能直接保留同一系数照搬求和。以上证明也说明对每个 $t>0$，式中全部几何项正且收敛。这个热版本将谱侧 $\sum_j e^{-t\lambda_j}$ 与几何侧相联系，是双曲三维空间迹公式的特殊情形。

## 54.5 由热迹恢复最短闭测地线长度及加权长度信息

由短时首项或 Weyl 律，Laplace 谱决定体积 $|M|$，所以谱决定函数

$$
 G(t)=\sqrt{4\pi t}\,e^t
       \left[\Theta_M(t)-\frac{|M|e^{-t}}{(4\pi t)^{3/2}}\right]
      =\sum_{[\gamma]\ne[1]}c_\gamma e^{-\ell_\gamma^2/(4t)},
 \quad c_\gamma=\frac{\ell_{\gamma,0}}{2D_\gamma}>0.
 \tag{54.9}
$$

所有长度有正下界，且任意有界长度区间只有有限多个共轭类：每条轴可以通过群作用移至固定紧基本域中的某一点；若长度有界，则相应元素对固定基点的位移亦有界（增加至多两倍基本域直径），已有轨道计数保证这类元素只有有限多个。设最短长度为 $L>0$，对应总系数 $c_L=\sum_{\ell_\gamma=L}c_\gamma>0$。对于固定 $t_0>0$，由正项性，$0<t<t_0$ 时

$$
 c_L e^{-L^2/(4t)}\le G(t)
 \le G(t_0)\exp\left[-\frac{L^2}{4}(1/t-1/t_0)\right].
$$

取对数乘 $-4t$ 并夹逼得到

$$
 \boxed{L^2=\lim_{t\downarrow0}(-4t\log G(t)).}
 \tag{54.10}
$$

固定 $t_0$ 的正收敛和亦支配归一化级数，故由支配收敛，

$$
 c_L=\lim_{t\downarrow0}e^{L^2/(4t)}G(t).
 \tag{54.11}
$$

减去已经确定的项 $c_Le^{-L^2/(4t)}$ 后，同法依次确定每个不同长度及其总权。由于权重含几何旋转角、原始长度及重数，同长度的多个轨道只给出系数总和，并不能由 (54.8) 直接独立解出每条轨道的旋转角或单独重数。这说明热迹所观测到的是带权长度数据，而不是未经加权的所有几何信息。

## 习题

<div data-mb-exercise="ch54-ex01">

**练习 54.1。** 从双曲面柱坐标计算轴向和转角方向的度量系数，再求轴向螺旋位移的距离公式 (54.5)。

</div>

<div data-mb-exercise="ch54-ex02">

**练习 54.2。** 若原始轴向等距平移长度为 $L>0$，旋转角为零，写出其第 $k$ 次幂所对应 (54.7) 的系数和指数。

</div>

<div data-mb-exercise="ch54-ex03">

**练习 54.3。** 比较两个原始长度同为 $L$、旋转角分别为 $0$ 与 $\pi$ 的假设共轭类所对应的系数，哪个较大？写出其比。

</div>

<div data-mb-exercise="ch54-ex04">

**练习 54.4。** 假设谱侧确定的 $G(t)$ 恰满足 $G(t)=3e^{-1/t}+4e^{-9/(4t)}+O(e^{-4/t})$。由 (54.10)–(54.11) 依次读出前两个不同长度及相应总权。

</div>

<div data-mb-exercise="ch54-ex05">

**练习 54.5。** 证明去掉已确定的最短长度项后，剩余函数要么为零，要么满足与 (54.10) 同型的极限，并说明为什么逆元素和幂迭代必须保持正确的共轭类计数。

</div>

[查看本章题解](SOLUTIONS.md#第五十四章)
