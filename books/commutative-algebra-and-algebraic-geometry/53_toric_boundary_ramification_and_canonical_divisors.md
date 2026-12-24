# 第五十三章　环面有限态射的边界分歧：原始射线与典范除子

上一章求出了有限环面覆盖的次数。即便稠密环面上的覆盖 étale，沿边界也可能出现分歧：最简单的情形是 $x\mapsto x^d$ 在 $0$ 处的零点重数由一变为 $d$。对任意同秩有限环面态射，这个重数由每条射线的原始格向量决定。它还控制边界除子的拉回，以及最高次微分的零极点阶。

## 53.1 原始向量和除子的赋值

设 $\varphi:N\hookrightarrow N'$ 是指数 $d$ 的格嵌入，$\Sigma=\varphi_\mathbb R^{-1}(\Delta)$，故有第五十二章的有限态射 $f:X_\Sigma\to X_\Delta$。每条源射线 $\rho$ 对应唯一目标射线 $\rho'=\varphi_\mathbb R(\rho)$。取各自格中的原始生成元 $v_\rho,v'_{\rho'}$，即射线上非零格点首次出现的位置。于是存在唯一正整数 $e_\rho$ 使
$$
 \varphi(v_\rho)=e_\rho v'_{\rho'}.
 \tag{53.1}
$$
令 $D_\rho,D'_{\rho'}$ 为相应的边界素除子。根据第四十章，字符的沿边界赋值为
$$
 \operatorname{ord}_{D_\rho}(\chi^m)=\langle m,v_\rho\rangle.
$$
因此对任意目标字符 $\chi^{m'}$，
$$
 \operatorname{ord}_{D_\rho}(f^*\chi^{m'})
 =\langle \varphi^*m',v_\rho\rangle
 =e_\rho\langle m',v'_{\rho'}\rangle.
 \tag{53.2}
$$
因为 $v'_{\rho'}$ 原始，可以选 $m'_0\in M'$ 与它配对一。相应字符在目标边界泛点是局部参数，拉回沿源边界的零点阶等于 $e_\rho$。这正是正规概形的边界离散赋值环之间的分歧指数。

## 53.2 射线图上的局部坐标

单射线图的坐标特别简单。原始向量 $v_\rho$ 可扩充为格基，选对偶格基 $m_0,m_1,\ldots,m_{n-1}$ 使 $\langle m_0,v_\rho\rangle=1$，其他配对为零。令 $x=\chi^{m_0},w_i=\chi^{m_i}$；则
$$
 U_\rho=\operatorname{Spec} k[x,w_1^{\pm1},\ldots,w_{n-1}^{\pm1}]
 \cong\mathbb A^1\times(\mathbb G_m)^{n-1}.
$$
目标同样选取原始射线适配坐标 $t,z_1,\ldots,z_{n-1}$。由 (53.2) 及简单单项式映射，拉回具有形状
$$
 f^*(t)=x^{e_\rho}w^a,\qquad
 f^*(z_j)=\prod_{i=1}^{n-1}w_i^{B_{ij}},
 \tag{53.3}
$$
其中 $a\in\mathbb Z^{n-1}$，$B$ 是整数方阵。$w^a$ 在整个射线图中都是单位，所以边界的方案逆像由 $x^{e_\rho}=0$ 切出，支持集为 $x=0$，一般并不约化。

在这些适配格基下，对偶格同态矩阵为分块三角矩阵
$$
 \begin{pmatrix}e_\rho&0\\a&B\end{pmatrix}.
$$
对行列式取绝对值，得到
$$
 d=e_\rho|\det B|.
 \tag{53.4}
$$
沿边界限制的态射是 $(n-1)$ 维环面的覆盖，由矩阵 $B$ 给出，其函数域次数由第五十二章等于 $|\det B|$。特别地 $d$ 可分解为分歧指数和剩余域次数的乘积；剩余域扩张未必可分，当基域是正特征时尤其不能忽略这一点。

## 53.3 Cartier 边界除子的拉回

对目标上的环面不变 Cartier 除子 $D'=\sum_{\rho'}c_{\rho'}D'_{\rho'}$，每个仿射图内可以用一支字符作为局部方程（第四十章）。使用 (53.2) 即得
$$
 \boxed{ f^*D'=\sum_{\rho\in\Sigma(1)}
        e_\rho c_{\varphi_\mathbb R(\rho)} D_\rho.}
 \tag{53.5}
$$
这是 Cartier 除子的真正拉回，而非只把支持集取逆像；系数必须带分歧指数。

局部图上具体可检查：若 $D'|_{U_\tau}$ 的方程为 $\chi^{m'_\tau}$，它在某射线上取阶 $\langle m'_\tau,v'_{\rho'}\rangle$。源图上拉回为 $\chi^{\varphi^*m'_\tau}$，相邻图上的比为单位，因为原比为单位且态射拉回单位仍是单位。因此 (53.5) 对应的是全局相容的 Cartier 数据。若目标只给了任意 Weil 除子且非 Cartier，不可直接引用一般 Cartier 拉回定义；不过正规有限满射可在余维一通过离散赋值环定义 Weil 除子的拉回周期，在本章的边界上仍给同一系数。

## 53.4 最高次微分与对数形式

现在假设基域特征 $0$ 或不整除 $d$。这样 $f$ 在稠密环面上是有限 étale 的（52.5），并且整数行列式在基域中非零。对 $M$ 一组格基 $m_1,\ldots,m_n$，定义其环面上的非零最高次微分
$$
 \omega_X=
 \frac{d\chi^{m_1}}{\chi^{m_1}}\wedge\cdots\wedge
 \frac{d\chi^{m_n}}{\chi^{m_n}}.
 \tag{53.6}
$$
更换格基使该形式只乘一个 $\pm1$，因为 $d\chi^{m+m'}/\chi^{m+m'}$ 是两项对数微分之和。在射线图适配坐标中，
$$
 \omega_X=\pm\frac{dx\wedge dw_1\wedge\cdots\wedge dw_{n-1}}
                  {xw_1\cdots w_{n-1}}.
$$
分子是该光滑图中处处非零的最高次微分，$w_i$ 为单位，所以沿 $D_\rho$ 有一阶极点。稠密环面内该形式处处非零且正则；任意不在边界中的素除子泛点落在稠密环面中，那里阶数为零。每个边界除子泛点所在的射线图又光滑，因此正规簇上的典范 Weil 除子可由这个有理顶次微分表示为
$$
 K_X=\operatorname{div}(\omega_X)
 =-\sum_{\rho\in\Sigma(1)}D_\rho.
 \tag{53.7}
$$
同样 $K_Y=-\sum_{\rho'\in\Delta(1)}D'_{\rho'}$。这里不要求高余维的奇点消失。式 (53.7) 定义的是典范 Weil 除子；当环面簇光滑时它自然对应典范线丛。

在任意固定格基下，若对偶格嵌入矩阵为 $A$，则微分的线性性与外积公式给
$$
 f^*\omega_Y=(\det A)\omega_X.
 \tag{53.8}
$$
因 $\det A=\pm d$ 在假设下为非零常数，两个有理形式在源上有相同除子。若基域特征整除 $d$，右式可能为零，不能对零形式取除子；这正是必须写清的限制。

## 53.5 分歧除子公式

继续假设特征不整除 $d$。在 (53.3) 的射线图上取目标和源的正则顶次微分
$$
 \eta_Y=dt\wedge\frac{dz_1}{z_1}\wedge\cdots\wedge\frac{dz_{n-1}}{z_{n-1}},
 \quad
 \eta_X=dx\wedge\frac{dw_1}{w_1}\wedge\cdots\wedge\frac{dw_{n-1}}{w_{n-1}}.
$$
由于 $f^*(dz_j/z_j)=\sum_i B_{ij}\,dw_i/w_i$，外积这 $n-1$ 个微分后已经含全部 $dw_i/w_i$。因此 $d(w^a)$ 项在与它外积时消失，而 $d(x^{e_\rho})=e_\rho x^{e_\rho-1}dx$。直接算得
$$
 f^*\eta_Y=e_\rho(\det B)x^{e_\rho-1}w^a\eta_X
$$
（按上述次序选取坐标时有此符号）。首个系数为非零常数，因为其绝对整数值是 $d$；$w^a$ 是单位。故余维一的微分行列式零点阶为 $e_\rho-1$。在稠密环面上 étale，所有非边界素除子均无此零点。以这些阶数定义分歧除子，得到
$$
 R=\sum_{\rho}(e_\rho-1)D_\rho,\qquad
 \boxed{K_X=f^*K_Y+R.}
 \tag{53.9}
$$
对一般正规环面簇，右侧的 $f^*K_Y$ 理解为有限态射的 Weil 除子拉回周期；若目标光滑，它就是通常 Cartier 拉回。式 (53.9) 还可直接用 (53.7) 和 (53.5) 的余维一系数验证。它是温和分歧情形的典范除子公式，不声称描述特征整除格指数时的不同理想或野分歧。

**计算例。** 在 $\mathbb P^1\times\mathbb P^1$ 上取 $(x,y)\mapsto(x^2,y^3)$。沿 $x=0,\infty$ 的射线分歧指数为 $2$，沿 $y=0,\infty$ 为 $3$。设 $H_x,H_y$ 分别为两类平行纤维的线性等价类，则
$$
 K_X=-2H_x-2H_y,\qquad
 f^*K_Y=-4H_x-6H_y,\qquad R=2H_x+4H_y.
$$
和式确实给 $K_X$。这里的横纵分歧由原始射线决定，而不是简单地把每条边界乘总次数 $6$。

## 习题

<div data-mb-exercise="ch53-ex01">

设格映射为 $v\mapsto dv$（$d\ge2$），源、目标均为射影直线扇面。计算两端的 $e_\rho$、分歧除子与典范除子公式，并写出在特征整除 $d$ 时哪一步失效。

</div>

<div data-mb-exercise="ch53-ex02">

设 $\varphi=\begin{pmatrix}2&1\\0&3\end{pmatrix}$，目标锥为第一象限，源锥为其逆像。求目标两条射线在源格中的原始向量、两边界的分歧指数、剩余轨道函数域次数。

</div>

<div data-mb-exercise="ch53-ex03">

在一个三维射线图中设拉回为 $t=x^4w_1^2w_2^{-1}$、$z_1=w_1^3$、$z_2=w_1w_2^2$。计算格指数、边界原像的局部方程，并在特征零下直接求 $f^*\eta_Y/\eta_X$。

</div>

<div data-mb-exercise="ch53-ex04">

对 $\mathbb P^2$ 的扇面，其射线为 $(1,0),(0,1),(-1,-1)$，取格映射为 $q$ 倍恒等且 $q>1$。设基域特征不整除 $q$，计算覆盖次数、所有边界分歧指数、分歧除子类，验证射影平面上 $K=-3H$ 的拉回公式。

</div>

<div data-mb-exercise="ch53-ex05">

设 $k$ 为特征 $p>0$ 的代数闭域，并取 $\mathbb A^2\to\mathbb A^2$ 上 $(x,y)\mapsto(x^p,y)$。分别计算边界 $x=0,y=0$ 的分歧指数、两条边界的剩余域次数以及顶次微分的拉回。说明为什么不能使用 (53.9) 的微分证明。

</div>
