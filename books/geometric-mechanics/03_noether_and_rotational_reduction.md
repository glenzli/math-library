# 第三章　旋转对称怎样少掉一个变量

一条平面轨迹有两个位置分量和两个动量分量。若能量只关心离原点多远，不关心朝向哪边，把整条轨迹转过去也会得到另一条解。这还没有告诉我们怎样少算一个变量：什么时候可以先解半径，再回头求角度？关键是把「旋转位置」和「旋转动量」看作同一个相空间变换，从它的瞬时速度算出一个守恒量。有了它，四个一阶方程会变成两条决定半径的方程，外加最后的一次积分。

## 3.1 生成一族变换的函数

**定义 3.1（构形的一参数作用）。** 设 $U\subset\mathbb R^d$ 为开集。一族光滑微分同胚 $\varphi_s:U\to U$，$s\in\mathbb R$，若关于 $(s,q)$ 光滑，且满足 $\varphi_0=\operatorname{id}$、$\varphi_{s+t}=\varphi_s\circ\varphi_t$，就称为一参数作用。其生成向量场是
$$
\xi(q)=\left.\frac{\partial}{\partial s}\varphi_s(q)\right|_{s=0}.
$$
例如平移 $\varphi_s(q)=q+se$ 的生成向量是常向量 $e$；平面绕原点逆时针旋转的生成向量是 $\xi(q_1,q_2)=(-q_2,q_1)$。

为同时变换动量，沿用命题 2.2 定义余切提升
$$
\widehat\varphi_s(q,p)=\bigl(\varphi_s(q),D\varphi_s(q)^{-\top}p\bigr).
$$
链式法则给出 $\widehat\varphi_{s+t}=\widehat\varphi_s\circ\widehat\varphi_t$。由同一命题，这个作用保持 $\omega$。

**命题 3.2（余切作用的 Hamilton 生成函数）。** 对定义 3.1 的作用，定义
$$
J_\xi(q,p)=p^\top \xi(q).
$$
余切提升 $\widehat\varphi_s$ 的生成向量场正是 $X_{J_\xi}$。

**证明。** 位置分量在 $s=0$ 的导数为 $\xi(q)$。写动量分量为 $P_s$，则恒有 $D\varphi_s(q)^\top P_s=p$。在 $s=0$ 求导得 $D\xi(q)^\top p+\left.\partial_s P_s\right|_{s=0}=0$。因此生成向量场为 $(\xi,-D\xi^\top p)$。另一方面 $\nabla_p J_\xi=\xi$，$\nabla_q J_\xi=D\xi^\top p$，命题 2.4 给出的向量场完全相同。

**定理 3.3（Hamilton 形式的 Noether 守恒）。** 设 $H:T^*U\to\mathbb R$ 为光滑 Hamilton 函数，$\widehat\varphi_s$ 如上。以下两条等价：

1. 对每个 $s\in\mathbb R$，$H\circ\widehat\varphi_s=H$。
2. 在 $X_H$ 的每条局部解曲线上，$J_\xi$ 为常数。

**证明。** 由命题 3.2 和交错性，
$$
dH(X_{J_\xi})=\omega(X_H,X_{J_\xi})
=-\omega(X_{J_\xi},X_H)=-dJ_\xi(X_H).
$$
条件 1 在 $s=0$ 求导给出左端为零，于是沿每条 Hamilton 解，$J_\xi$ 的时间导数为零。若条件 2 成立，对每个初值取从该点出发的局部解，在初始时刻求导可得 $dJ_\xi(X_H)=0$ 在各点成立。因此 $dH(X_{J_\xi})=0$。由一参数作用的复合律，$s\mapsto\widehat\varphi_s(q,p)$ 的速度在任一 $s$ 都是该点的生成向量 $X_{J_\xi}$。沿这条完整的对称轨道求导得到 $H$ 不变，即为条件 1。

**推论 3.4（Lagrange 形式）。** 设光滑的 $L(q,v)$ 在构形作用及其速度提升下不变，即 $L(\varphi_s(q),D\varphi_s(q)v)=L(q,v)$。沿每一条二次可微的 Euler–Lagrange 解，
$$
\nabla_v L(q,\dot q)^\top\xi(q)
$$
是常数。这里不必假设 Legendre 映射可逆。

**证明。** 固定 $(q,v)$ 对不变式在 $s=0$ 求导，得 $\nabla_q L^\top\xi+\nabla_v L^\top D\xi\,v=0$。另一方面，沿 Euler–Lagrange 解对所述量求导，并用 $\frac{d}{dt}\nabla_v L=\nabla_q L$，所得正是上述表达式，其中 $v=\dot q$，故导数为零。在第二章的正则情形下，令 $p=\nabla_v L$，这一个量就是命题 3.2 的 $J_\xi$。

## 3.2 在极坐标中分开半径和角度

考虑去掉原点的平面 $U=\mathbb R^2\setminus\{0\}$，以及
$$
H(q,p)=\frac{|p|^2}{2m}+V(|q|),\qquad m>0
$$
其中 $V:(0,\infty)\to\mathbb R$ 光滑。旋转是正交变换，动量的变换矩阵也是同一旋转矩阵，因此它不改 $H$。用定义 3.1 的生成向量，定理 3.3 得到角动量
$$
\ell=q_1p_2-q_2p_1
$$
沿运动保持常值。

**命题 3.5（极坐标的共轭动量）。** 写 $q=r e_r$，其中 $r>0$、$e_r=(\cos\theta,\sin\theta)^\top$，令 $e_\theta=(-\sin\theta,\cos\theta)^\top$。角度 $\theta$ 按模 $2\pi$ 理解，在小角区间里可取实数坐标。极坐标的共轭动量为
$$
p_r=p^\top e_r,\qquad p_\theta=r p^\top e_\theta=\ell .
$$
在局部坐标 $(r,\theta,p_r,\ell)$ 下，相空间的一形式、辛形式及能量分别为
$$
\vartheta=p_r\,dr+\ell\,d\theta,\qquad
\omega=dr\wedge dp_r+d\theta\wedge d\ell,\qquad
H=\frac{p_r^2}{2m}+\frac{\ell^2}{2mr^2}+V(r).
$$

**证明。** $dq=e_r\,dr+r e_\theta\,d\theta$，因此计算 $p^\top dq$ 就得 $p_r,p_\theta$，并给出 $\vartheta$；对它取负外微分得 $\omega$。因为 $q_1=r\cos\theta$、$q_2=r\sin\theta$，所以 $r p^\top e_\theta=q_1p_2-q_2p_1$。正交单位基 $(e_r,e_\theta)$ 给出 $|p|^2=p_r^2+\ell^2/r^2$。不同角度分支只相差一个常数 $2\pi j$，所以这些微分式在相邻图的交集相同。

**定理 3.6（固定角动量后的约化与重建）。** 固定 $c\in\mathbb R$。在 $\ell=c$ 的相空间中，把只相差旋转的状态认作同一个状态，所得约化空间为 $(0,\infty)\times\mathbb R$，由 $(r,p_r)$ 标记，辛形式为 $dr\wedge dp_r$。约化 Hamilton 函数为
$$
H_c(r,p_r)=\frac{p_r^2}{2m}+V_{\mathrm{eff}}(r),\qquad
V_{\mathrm{eff}}(r)=V(r)+\frac{c^2}{2mr^2}.
$$
若已求得约化解 $(r(t),p_r(t))$，取任一初始角 $\theta_0$，则在同一存在区间内，用
$$
\theta(t)=\theta_0+\int_{t_0}^t\frac{c}{m r(s)^2}\,ds\pmod{2\pi}
$$
与 $q=r e_r$、$p=p_r e_r+(c/r)e_\theta$ 重建原解。

**证明。** 在命题 3.5 的坐标中，旋转只改变 $\theta$，不改 $r,p_r,\ell$。因此在 $\ell=c$ 上，一条旋转轨道对应唯一一对 $(r,p_r)$，每一对都能令 $\theta=0$ 得到一个代表。该层面是 $(0,\infty)\times \mathbb R\times S^1$，旋转商就是去掉 $S^1$ 因子。把 $\omega$ 限制在这个层面时 $d\ell$ 在切向量上为零，所以限制式恰是从 $(r,p_r)$ 平面拉回的 $dr\wedge dp_r$，该形式在商上非退化。

按命题 2.4，在整个极坐标相空间中的方程是
$$
\dot r=p_r/m,\qquad
\dot p_r=\ell^2/(mr^3)-V'(r),\qquad
\dot\theta=\ell/(mr^2),\qquad
\dot\ell=0 .
$$
第一、二式在 $\ell=c$ 时正是由 $H_c$ 生成的两条方程；第三式直接积分，第四式因重建中 $\ell=c$ 而满足。通过命题 2.2 的坐标换回，重建曲线解原方程。这里的约化只证明了穿孔平面上的旋转例子，不把原点的坐标奇性或一般群作用的商空间一并处理。

## 3.3 圆周运动其实是约化空间里的定点

**例题 3.7（平面谐振子的圆轨道）。** 设 $V(r)=kr^2/2$，$k>0$，固定 $c\ne0$。圆周运动要求 $r$ 不变，因此 $p_r=0$，并且
$$
kr_*=\frac{c^2}{mr_*^3},
\qquad
r_*^4=\frac{c^2}{mk}.
$$
正半轴上只有一个这样的半径。由于 $c^2/(mr_*^2)=kr_*^2$，约化能量为 $H_c(r_*,0)=kr_*^2=|c|\sqrt{k/m}$；角速度为 $c/(mr_*^2)=\operatorname{sgn}(c)\sqrt{k/m}$。这不是原相空间的定点：在径向不动时，角度仍匀速转动。

再看小的径向偏差。有效势有
$$
V_{\mathrm{eff}}''(r_*)=k+\frac{3c^2}{mr_*^4}=4k.
$$
对约化方程作一阶线性化，径向偏差 $\delta r$ 满足 $m\,\delta\ddot r+4k\,\delta r=0$，因此线性化的径向角频率是 $2\sqrt{k/m}$。径向变量与绕圈角度的频率不是同一个数。练习 3.5 还会用原方程给出 $r^2$ 的精确运动式，检验这个结论。

## 继续阅读

- Jerrold E. Marsden、Tudor S. Ratiu，[Introduction to Mechanics and Symmetry](https://authors.library.caltech.edu/records/j9zf6-n7a11)，动量映射与约化部分将本章的构造放进一般群作用的背景；本章只证明余切提升的一参数情况及平面旋转的显式约化。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1（平移对称把质心和相对坐标分开）。** 一维两质点的 Hamilton 函数为 $H=p_1^2/(2m_1)+p_2^2/(2m_2)+V(q_1-q_2)$，其中 $m_1,m_2>0$，$V$ 光滑。由平移作用求守恒量，并对质心坐标 $Q=(m_1q_1+m_2q_2)/(m_1+m_2)$、相对坐标 $r=q_1-q_2$ 找出对应的动量。把 $H$ 写成新变量，并说明质心的运动。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2（角动量并不总守恒）。** 设 $H=\tfrac12(p_1^2+p_2^2)+\tfrac12(k_1 q_1^2+k_2 q_2^2)$，其中 $k_1,k_2>0$。直接计算 $\ell=q_1p_2-q_2p_1$ 的时间导数，并判定何时它在每一条解上守恒。与构形旋转对称性比较。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3（四次势的定半径运动）。** 取 $V(r)=kr^4/4$，$k>0$，固定 $c\ne0$。由约化方程计算圆周运动的半径、角速度及径向线性化角频率。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4（角动量挡住了原点）。** 设 $V(r)\ge V_{\min}$ 在 $r>0$ 上成立，并设一条运动的角动量为 $c\ne0$、能量为 $E$。证明半径有严格正的统一下界，写出它对 $m,c,E,V_{\min}$ 的依赖。对 $c=0$ 的情况，用标准平面谐振子给出运动到达原点的一个例子。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5（不线性化，直接算半径平方）。** 对例题 3.7 的平面谐振子，固定角动量 $c\ne0$ 和能量 $E$。令 $s(t)=|q(t)|^2$。从笛卡尔方程证明
$$
\ddot s+\frac{4k}{m}s=\frac{4E}{m},
\qquad
(s-E/k)^2+\frac{\dot s^2}{4k/m}=\left(\frac{E}{k}\right)^2-\frac{c^2}{mk}.
$$
由此判断何时半径恒定，并给出非恒定时 $s$ 的周期。

</div>
