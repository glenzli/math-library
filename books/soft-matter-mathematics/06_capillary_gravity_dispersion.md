# 第六章　液面的波长怎样决定重力与表面张力谁占上风

给平静的水面一个很宽的起伏，再在同一片水面上做出一排细纹。恢复平面的力量还是第五章的重力和表面张力，但它们推动的并不只是水面上的那一层：短波主要带动近表面的流体，长波却能动到更深处。只写恢复力还算不出波的速度，必须连上下面和上面的流动。本章从两层液体的势函数求出每个波数所带动的等效惯性，再把它与静态能量合在一起。

## 6.1 接口上下共同决定速度与压力

取水平坐标 $\boldsymbol r$，竖直坐标 $z$ 向上；静止界面位于 $z=0$。下层、上层分别占 $-d_-<z<0$、$0<z<d_+$，其中 $d_\pm>0$，密度分别为常数 $\rho_->0,\rho_+>0$。假定流体不可压、无黏且无旋，外壁不透流，平衡时无背景流动。这里只保留界面高度 $\eta(\boldsymbol r,t)$ 及速度势 $\phi_\pm(\boldsymbol r,z,t)$ 的线性项，忽略界面斜率和速度的乘积。通常取下层不轻于上层，即 $\rho_-\ge\rho_+$；只在最后讨论密度倒置的线性方程。

速度是 $\nabla\phi_\pm$，不可压给出 $\Delta\phi_\pm=0$，这里的 Laplace 算子包含竖直方向。上下壁分别满足 $\partial_z\phi_-(-d_-)=0$、$\partial_z\phi_+(d_+)=0$。界面随流体一起移动，在线性阶同一高度变化率对应两侧相同的向上速度：
$$
\partial_t\eta=\partial_z\phi_-(0)=\partial_z\phi_+(0).
$$
这里速度的符号都按竖直坐标，不按两层各自的外法向。

沿用第五章的表面张力 $\gamma>0$ 与高度系数 $\kappa=(\rho_--\rho_+)g$，其中 $g>0$。在周期水平区域内，小坡度表面能的二次部为 $\tfrac12\gamma\int|\nabla_{\!r}\eta|^2d\boldsymbol r$；沿变分积分分部，给出压力跳跃的线性曲率项 $-\gamma\Delta_r\eta$，所取跳跃方向是下层压力减上层压力。由线性 Euler 方程 $\rho_\pm\partial_t\nabla\phi_\pm=-\nabla p'_\pm$，扣掉静水压力后，时间变化的那一部分压力在非零水平模式上是 $p'_\pm=-\rho_\pm\partial_t\phi_\pm$。还需把静水压力从 $z=0$ 挪到 $z=\eta$，高度修正为 $-\rho_\pm g\eta$。于是界面的动态条件为
$$
-\rho_-\partial_t\phi_-(0)+\rho_+\partial_t\phi_+(0)-\kappa\eta
=-\gamma\Delta_r\eta .
\tag{6.1}
$$
对只随时间变化的压力参考值，可以通过势的加法常数改变；它与这里关注的非零水平模式无关。固定两层体积时，界面的零波数（空间平均高度）也不会自由振动。

## 6.2 一个波数看到多少流体惯性

**命题 6.1（两层有限深度的线性色散）。** 对水平 Fourier 模式 $e^{i\boldsymbol k\cdot\boldsymbol r}$，设 $k=|\boldsymbol k|>0$。其界面振幅 $a(t)$ 满足
$$
m(k)\ddot a+K(k)a=0,\qquad
m(k)=\frac{\rho_-\coth(kd_-)+\rho_+\coth(kd_+)}{k},
\qquad K(k)=\kappa+\gamma k^2.
\tag{6.2}
$$
若 $K(k)>0$，角频率 $\omega(k)=\sqrt{K(k)/m(k)}$，即
$$
\omega(k)^2=\frac{\kappa k+\gamma k^3}
{\rho_-\coth(kd_-)+\rho_+\coth(kd_+)}.
\tag{6.3}
$$

**证明。** 将势写成同一个水平因子乘竖直系数 $\Phi_\pm(z,t)$，则 $\partial_z^2\Phi_\pm=k^2\Phi_\pm$。壁处导数为零，故系数关于各自的壁只留下双曲余弦。用界面导数等于 $\dot a$ 定出系数：
$$
\Phi_-(z,t)=\frac{\cosh(k(z+d_-))}{k\sinh(kd_-)}\dot a(t),
\qquad
\Phi_+(z,t)=-\frac{\cosh(k(d_+-z))}{k\sinh(kd_+)}\dot a(t).
$$
上层的负号保证 $\partial_z\Phi_+(0,t)$ 也是 $\dot a$。将 $z=0$ 的值代入式（6.1），再用 $\Delta_r e^{i\boldsymbol k\cdot\boldsymbol r}=-k^2 e^{i\boldsymbol k\cdot\boldsymbol r}$，得到式（6.2）。当 $K>0$ 时振幅作简谐运动，频率由此读出。

式（6.2）也能用能量来理解。取一个实水平 Fourier 模式 $\psi$，在周期单元上归一化为 $\int\psi^2\,d\boldsymbol r=1$。写 $\phi_\pm=\Phi_\pm\psi$，对两层的调和势分别用 Green 公式：
$$
\frac12\sum_{\pm}\rho_\pm\int|\nabla\phi_\pm|^2\,d\boldsymbol r\,dz
=\frac12\bigl[\rho_-\Phi_-(0)-\rho_+\Phi_+(0)\bigr]\dot a
=\frac12 m(k)\dot a^2 .
$$
壁处不透流，水平边周期相消；两层在界面处的外法向相反，故两项以减号相接。界面势能为 $K(k)a^2/2$，可由小坡度面积项与第五章的重力项相加得到。因此 $m(k)$ 就是模态看到的流体惯性，并非界面上真的有等质量的一张膜。两项能量相加后时间导数为 $\dot a(m\ddot a+Ka)=0$。若上方是恒压且忽略惯性的环境，可以去掉上层的惯性项，$\kappa$ 则用液体与可忽略密度的上层之差计算；这个单层极限与 [MIT 的界面现象课程讲义](https://ocw.mit.edu/courses/18-357-interfacial-phenomena-fall-2010/04759cfc15c79928ca9f72a18b3864dd_MIT18_357F10_lec_all.pdf#page=80) 中的重力毛细波公式一致。

## 6.3 深处不动与整层一起动是两种极限

若 $kd_-,kd_+$ 都很大，$\coth(kd_\pm)\to1$。这时速度势随离开界面的距离按 $e^{-k|z|}$ 近似衰减，深层公式为
$$
\omega^2=\frac{\kappa k+\gamma k^3}{R},\qquad R=\rho_-+\rho_+ .
$$
若两层的 $kd_\pm$ 都很小，$\coth(kd_\pm)\sim 1/(kd_\pm)$。写 $D=\rho_-/d_-+\rho_+/d_+$，则 $\omega^2\sim k^2(\kappa+\gamma k^2)/D$。因此 $\kappa>0$ 的浅层长波有近似恒定相速度 $\sqrt{\kappa/D}$，而 $\kappa=0$ 时 $\omega\sim k^2\sqrt{\gamma/D}$；不能把深层的 $k^{3/2}$ 指数照搬到浅层。若只有一层够深，须保留另一层的深度因子。

**例题 6.2（深层波何时相速度最小）。** 在两层都取无限深的模型中，假设 $\kappa>0$。令 $c_p=\omega/k$、$c_g=d\omega/dk$（后者是窄波包在传播方向的一阶速度），则
$$
c_p^2=\frac{\kappa/k+\gamma k}{R},\qquad
\frac{c_g}{c_p}=\frac{\kappa+3\gamma k^2}{2(\kappa+\gamma k^2)}.
$$
因此 $c_p$ 恰在 $k_c=\sqrt{\kappa/\gamma}$ 最小，并在那里 $c_g=c_p$。重力主导时 $c_g/c_p\to1/2$，表面张力主导时趋于 $3/2$。波数 $k_c$ 对应于波长 $2\pi\sqrt{\gamma/\kappa}$，并非直接等于第五章毛细长度 $\sqrt{\gamma/\kappa}$。例如在一致的尺度单位中若 $(\kappa,\gamma,R)=(9,1,6)$，则 $k_c=3$、该处两种速度均为 $1$。

若 $\rho_->\rho_+$ 改为 $\rho_-<\rho_+$，式（6.2）的惯性仍正，但当 $k<\sqrt{-\kappa/\gamma}$ 时恢复系数为负，方程给出一支指数增长解，而不是实振荡频率；在等号处，振幅是时间的仿射函数。这个判别只属于给定平界面的线性模型，不预测扰动变大之后的形状。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1**　考虑单层液体深度 $d$、密度 $\rho$，上方恒压且忽略其惯性。由式（6.3）展开小 $k$ 时的 $\omega^2$，求出 $k^2$ 项与 $k^4$ 项，并解释为什么 $k^2$ 项的系数不含表面张力。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2**　若 $d_-=d_+=d$、$\kappa\ge0$，把式（6.3）化为深层频率平方乘一个深度因子。取 $kd=\tfrac12\log 3$，两者的频率平方和频率各相差多少倍？

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3**　对式（6.2）中的一个归一化实模式，取 $K>0$，从 $a(0)=a_0\ne0,\dot a(0)=0$ 出发。分别求界面势能和流体动能，并证明它们在一个周期上的时间平均相同。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4**　对深层公式 $\omega^2=(\kappa k+\gamma k^3)/R$，其中 $\kappa,\gamma>0$，不用直接解三次方程，求相速度最小值的闭式，并据 $c_g=c_p+k c_p'$ 判断其两侧的相速度与群速度的大小关系。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5**　在一个水平周期为 $L$ 的一维区域中，假定 $\kappa<0$，并排除零波数模式。用 $L,\kappa,\gamma$ 给出有指数增长的非零波数个数（分清正波数个数和实正弦、余弦模式个数），以及何时会出现一个不振荡也不指数增长的非零波数。

</div>
