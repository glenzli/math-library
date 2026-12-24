# 第二十章　同样的转角，截面为什么会沿杆轴翘曲

把一根圆杆和一根椭圆杆各扭一点，两根杆的横截面都能转过同样的角度，但不见得还能各自保持在原来的平面内。椭圆杆的侧面不受外力，为了让剪应力不穿出边界，截面不同位置会沿轴前后错开。本章先从这个位移写出应力，再换成一个二维 Poisson 方程，直接算出截面形状如何影响给定扭转需要的力矩。

## 20.1 横截面转动，轴向位移允许自行调整

设 $\Omega\subset\mathbb R^2$ 是有光滑边界的有界单连通截面，材料均匀、各向同性，剪切模量为 $G>0$。对同一截面形状沿 $z$ 方向延展的棱柱体，采用 Saint-Venant 自由扭转位移形式
$$
 u_x=-\theta zy,\qquad u_y=\theta zx,\qquad u_z=\theta w(x,y).
 \tag{20.1}
$$
这里 $\theta$ 是每单位长度的小转角，$w$ 是截面翘曲函数，允许相差一个无关的常数。我们研究侧面无牵引、两端能够自由翘曲的纯扭转模式；若端部夹具强迫截面保持平面，端部附近一般不满足这个形式。由[小应变定义](01_deformation_and_infinitesimal_strain.md)，非零工程剪应变为 $2\varepsilon_{xz}=\theta(w_x-y)$、$2\varepsilon_{yz}=\theta(w_y+x)$。记
$$
 b=(-y,x),\qquad q=b+\nabla w,\qquad
 (\sigma_{xz},\sigma_{yz})=G\theta q.
 \tag{20.2}
$$
无体力平衡和侧面零牵引成为 $\operatorname{div}q=0$、$q\cdot n=0$。等价地，翘曲函数在 $H^1(\Omega)/\mathbb R$ 中极小化 $\int_\Omega|b+\nabla w|^2$。有界、连通、光滑截面的 Poincaré 不等式保证零均值代表上的强制性，二次型因此有唯一极小者；其一阶条件为
$$
 \int_\Omega q\cdot\nabla v=0,\qquad v\in H^1(\Omega).
 \tag{20.3}
$$
这条式子既承载了内部平衡，又包含自然的边界条件。取 $v=w$ 即见最优剪应力与翘曲梯度在能量内积下正交。

## 20.2 一个零边值的应力势

**定理 20.1（单连通截面的 Prandtl 势）。** 取 $\phi$ 解
$$
 -\Delta\phi=2\quad\text{于 }\Omega,\qquad \phi=0\quad\text{于 }\partial\Omega .
 \tag{20.4}
$$
则 (20.2) 的归一化剪应力为 $q=(\phi_y,-\phi_x)$。定义扭转的截面常数 $J=\int_\Omega |q|^2$，实际扭矩及每单位长度储能分别为
$$
 M=G\theta J,\qquad U=\frac12G\theta^2J,\qquad
 J=\int_\Omega|\nabla\phi|^2=2\int_\Omega\phi.
 \tag{20.5}
$$

**证明。** 令 $q=(\phi_y,-\phi_x)$，散度自动为零，边界上 $q\cdot n$ 是 $\phi$ 的切向导数，因此也为零。约定二维旋度 $\operatorname{curl}q=\partial_xq_y-\partial_yq_x$，故 $\operatorname{curl}q=-\Delta\phi=2=\operatorname{curl}b$。于是 $q-b$ 无旋；因 $\Omega$ 单连通，沿路径积分给出单值的 $w$，使 $q-b=\nabla w$。这个 $q$ 满足 (20.3)，故是极小者的应力场。

端面剪应力产生的轴向力矩为 $G\theta\int_\Omega(xq_y-yq_x)=G\theta\int_\Omega b\cdot q$。在 (20.3) 中取 $v=w$ 后，$\int b\cdot q=\int |q|^2$。储能来自线性本构下剪应力与工程剪应变乘积的一半；用 $\phi$ 检验 (20.4) 则得最后的积分恒等式。$\square$

势的边界值不是任意的位移约束，而是把侧面的无牵引改写成“势沿边界为常数”，并在唯一边界上固定零点。由 (20.4) 还可得到一个可以用于近似计算的变分式：
$$
 J=\max_{v\in H_0^1(\Omega)}
       \left(4\int_\Omega v-\int_\Omega|\nabla v|^2\right).
 \tag{20.6}
$$
因为括号中等于 $J-\|\nabla(v-\phi)\|_2^2$，任意合格的试探势给下界；反之在翘曲极小化式中随便取一个试探翘曲，只会给上界。两个方向不必借助同一个数值解。

## 20.3 圆与椭圆：极惯性矩何时会高估

半径为 $R$ 的圆截面上，$\phi=(R^2-x^2-y^2)/2$，所以 $q=b$、$w$ 可取零，且 $J=\pi R^4/2$。圆的切向本来就沿着 $b$；不需要靠翘曲消去侧面牵引。

椭圆截面满足 $x^2/a^2+y^2/b_0^2<1$，以 $b_0$ 表示短或长半轴之一，避免与向量 $b$ 混淆。直接检验
$$
 \phi=C\left(1-\frac{x^2}{a^2}-\frac{y^2}{b_0^2}\right),\qquad
 C=\frac{a^2b_0^2}{a^2+b_0^2}
$$
满足 (20.4)，从而
$$
 w=\frac{b_0^2-a^2}{a^2+b_0^2}\,xy,\qquad
 J=\frac{\pi a^3 b_0^3}{a^2+b_0^2}.
 \tag{20.7}
$$
这是用单位圆换元算出的，单位圆上 $\int(1-r^2)=\pi/2$。若强行忽略翘曲，试探值成为极惯性矩 $I_p=\int_\Omega(x^2+y^2)$，椭圆上的比为 $J/I_p=4a^2b_0^2/(a^2+b_0^2)^2$，只有两轴等长才为一。想核对工程惯例中的不同符号，可参考 [MIT 棱柱杆扭转课程讲义](https://ocw.mit.edu/courses/16-20-structural-mechanics-fall-2002/resources/unit10/)；本书以 $q=(\phi_y,-\phi_x)$ 和 (20.4) 为准。

[下一章](21_hollow_section_torsion_and_warping_periods.md)将直接做空心圆杆。如果把内壁上的势也任意设成零，虽然还能解 Poisson 方程，却会丢掉翘曲单值这个条件。

## 习题

<div data-mb-exercise="ch20-ex01">

**20.1　更换截面坐标原点。** 把原点平移到物理截面中的任意点 $p=(p_x,p_y)$，写出新的刚性转动场与原来的差，再给出相应翘曲的改法，证明 $q$ 和 $J$ 都不变。

</div>

<div data-mb-exercise="ch20-ex02">

**20.2　椭圆在边界上确实没有侧牵引。** 对 (20.7) 的 $w$ 算出两个剪应力分量，直接和椭圆法向量点乘；再以截面积固定的方式令半轴比趋于无穷，求 $J$ 的极限。

</div>

<div data-mb-exercise="ch20-ex03">

**20.3　把势和翘曲给出的两个区间端点相减。** 对任意截面试探 $v\in H_0^1(\Omega)$、$z\in H^1(\Omega)$，证明
$$
 \int_\Omega|b+\nabla z|^2-\left(4\int_\Omega v-\int_\Omega|\nabla v|^2\right)
  =\|\nabla(z-w)\|_2^2+\|\nabla(v-\phi)\|_2^2.
$$
何时这条区间宽度正好为零？

</div>

<div data-mb-exercise="ch20-ex04">

**20.4　等边三角形的三次势。** 把本章的弱 Dirichlet 势应用于边长 $s$、高 $h$ 的等边三角形。用三个重心坐标 $\lambda_i$ 验证 $\phi=2h^2\lambda_1\lambda_2\lambda_3$ 解 (20.4)，并求 $J$。可用 $\int_\Omega\lambda_1\lambda_2\lambda_3=|\Omega|/60$，也可自行积分。

</div>

<div data-mb-exercise="ch20-ex05">

**20.5　同形放大，以及截面包含给的夹界。** 对放大因子 $s>0$ 写出 $\Omega$ 到 $s\Omega$ 的势缩放，并证明 $J(s\Omega)=s^4J(\Omega)$。若截面包含半径 $r$ 的圆盘且被半径 $R$ 的圆盘包含，结合 (20.6) 夹住 $J$。

</div>
