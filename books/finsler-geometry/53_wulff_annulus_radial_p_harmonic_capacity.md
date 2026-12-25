# 第五十三章　用范数球代替圆球后，为什么环域上的 p 调和函数仍然能一维精确求出

在欧氏几何中，圆环上仅依赖半径的调和函数可由径向常微分方程求出。从上一章的变分定义出发可见，非欧范数的 Laplace 算子往往非线性，但如果选择与切向范数相配的径向变量，仍然可以恢复完全相同的径向通量方程。本章用这种结构计算 Wulff 环域的精确容量，并分清不同能量指数的边界极限。

## 53.1 Wulff 半径与单位径向通量

沿用上一章可逆、光滑强凸的 Minkowski 范数 $F$，余切范数 $H=F^*$，维数 $n\ge2$。令 $r=F(x)$，其水平集 $r=a$ 是范数球 $aB_F$ 的边界。对 $x\ne0$，由凸性和一级齐次性，

$$
 dr(x)=F(x)=r,\qquad dr(v)\le F(v)
 \quad(v\in\mathbb R^n).
$$

第一式是 Euler 齐次恒等式，第二式由 $F(v)\ge F(x)+dF_x(v-x)=dF_x(v)$ 得到。于是 $H(dr)\le1$，在 $v=x/r$ 取得等号，且强凸性保证极值方向唯一。这给出两个精确式

$$
 \boxed{H(dr)=1,\qquad dH_{dr}=\frac{x}{r}.}
 \tag{53.1}
$$

所以对于 $u(x)=g(r)$，由 $F,H$ 的可逆性及 $dH$ 的正零阶齐次性，当 $g'(r)\ne0$ 时

$$
 A_p(du)=|g'(r)|^{p-2}g'(r)\frac{x}{r}.
 \tag{53.2}
$$

在 $g'=0$ 时右端系数解释为零，仍有相等。若范数不可逆，$g'<0$ 时需对 $H(-dr)$ 和 $dH_{-dr}$ 作另行计算；不能在非对称 Finsler 空间无条件地照搬 (53.2)。

## 53.2 散度化为一个通量常数

记 $b(r)=|g'(r)|^{p-2}g'(r)$，假定 $b$ 在所考虑开区间可微。直接利用 $x\cdot dr=r$，对 $b(r)x/r$ 求散度得到

$$
 \begin{aligned}
 \operatorname{div}(b(r)x/r)
 &=n\,b(r)/r+r(b(r)/r)'\\
 &=b'(r)+\frac{n-1}{r}b(r).
 \end{aligned}
$$

因此

$$
 \boxed{\Delta_{F,p}(g\circ F)=r^{1-n}
          \frac{d}{dr}\left(r^{n-1}|g'|^{p-2}g'\right).}
 \tag{53.3}
$$

这里导数没有任何 Euclidean 球的逼近误差；它仅来自 Euler 齐次性和匹配的对偶范数。于是径向 $p$-调和在连通环域中等价于有常数 $c$ 使

$$
 r^{n-1}|g'|^{p-2}g'=c.
 \tag{53.4}
$$

若 $c=0$ 则 $g$ 常值。若 $c\ne0$，实数函数 $t\mapsto |t|^{p-2}t$ 是严格递增双射，故

$$
 g'(r)=\operatorname{sgn}(c)|c|^{1/(p-1)}
                  r^{-(n-1)/(p-1)}.
 \tag{53.5}
$$

因而非恒定基本径向 $p$-调和函数是 $r^{(p-n)/(p-1)}$（当 $p\ne n$）或 $\log r$（当 $p=n$）的仿射组合。

## 53.3 环域中的唯一极小函数

令 $0<a<b$，$\Omega_{a,b}=\{x:a<F(x)<b\}$，在内边界取 $u=0$，外边界取 $u=1$。定义

$$
 I(a,b)=\int_a^b r^{-(n-1)/(p-1)}\,dr>0,\qquad
 g_{a,b}(r)=\frac{I(a,r)}{I(a,b)}.
 \tag{53.6}
$$

它的导数严格为正；在闭环上连续光滑，并满足给定迹。由 (53.4) 其径向通量常数为 $I(a,b)^{1-p}$，所以 $u_{a,b}=g_{a,b}\circ F$ 在整个开环上古典 $p$-调和，从积分分部得弱解。上一章的严格凸变分论证证明它是所有同迹 Sobolev 函数中（不仅是径向函数）的唯一极小函数。这一步不需要假定范数球具有旋转群；一般非欧范数的对称群可以非常小。

写 $\alpha=(p-n)/(p-1)$，则

$$
 g_{a,b}(r)=
 \begin{cases}
 \displaystyle\frac{r^\alpha-a^\alpha}{b^\alpha-a^\alpha},&p\ne n,\\[6pt]
 \displaystyle\frac{\log(r/a)}{\log(b/a)},&p=n.
 \end{cases}
 \tag{53.7}
$$

当 $p<n$ 时分子和分母都可能为负，但它随 $r$ 增大，符合指定的边界值。可逆范数亦允许反过来取内一外零，函数 $1-u_{a,b}$ 同样是弱解和唯一极小点。

## 53.4 精确容量与环域标度

在本章约定的 Lebesgue 测度下，定义 $p$-容量为不带 $1/p$ 系数的能量极小值

$$
 \operatorname{Cap}_{F,p}(a,b)
 =\inf_{\operatorname{Tr}_{r=a}u=0,\ \operatorname{Tr}_{r=b}u=1}
       \int_{\Omega_{a,b}} H(du)^p\,dx.
 \tag{53.8}
$$

记 $\omega_F=|B_F|$。比例变换给 $|\{F(x)<r\}|=\omega_F r^n$，故对任何非负径向可测函数 $\varphi$，

$$
 \int_{\Omega_{a,b}}\varphi(F(x))\,dx
   =n\omega_F\int_a^b \varphi(r)r^{n-1}\,dr.
 \tag{53.9}
$$

这是半径推前测度的密度式；无需使用 Euclidean 球面上的面积元。将唯一极小函数代入 (53.8)，由 $H(du)=g'(r)=I(a,b)^{-1} r^{-(n-1)/(p-1)}$，得

$$
 \begin{aligned}
 \operatorname{Cap}_{F,p}(a,b)
 &=n\omega_F I(a,b)^{-p}\int_a^b r^{n-1-p(n-1)/(p-1)}\,dr\\
 &=\boxed{n\omega_F I(a,b)^{1-p}}.
 \end{aligned}
 \tag{53.10}
$$

特别地，

$$
 \operatorname{Cap}_{F,n}(a,b)=n\omega_F(\log(b/a))^{1-n}.
 \tag{53.11}
$$

对任何 $\rho>0$，变量替换表明 $I(\rho a,\rho b)=\rho^{(p-n)/(p-1)}I(a,b)$，由 (53.10) 得

$$
 \operatorname{Cap}_{F,p}(\rho a,\rho b)=
 \rho^{n-p}\operatorname{Cap}_{F,p}(a,b).
 \tag{53.12}
$$

在临界指数 $p=n$ 时容量恰好尺度不变。换用 BH 测度时乘上 $\omega_n/\omega_F$，其中 $\omega_n$ 为 Euclidean 单位球体积；因此该径向模型的 BH 环容量数值独立于 $B_F$ 的形状。HT 测度则乘 $|B_F^\circ|/\omega_n$，容量因子与体积积 $\omega_F|B_F^\circ|$ 有关。

## 53.5 无限外环的极限和非零点通量

固定 $a>0$ 令 $b\to\infty$。若 $1<p<n$，$\alpha<0$，且 $I(a,\infty)=a^\alpha/(-\alpha)$，故环容量极限为

$$
 \lim_{b\to\infty}\operatorname{Cap}_{F,p}(a,b)
  =n\omega_F\left(\frac{n-p}{p-1}\right)^{p-1}a^{n-p}.
 \tag{53.13}
$$

若 $p\ge n$，$I(a,b)\to\infty$，容量极限为零。不过后者不表示存在取固定不同内边界和无穷远值的零能量函数，而只是有限外环容量的极限；零能量函数在连通环的梯度必须为零。

也可从 (53.4) 直接计算点通量。令非零径向常通量 $c$ 对应向量场

$$
 X(x)=c\,\frac{x}{F(x)^n}.
$$

它在原点外散度为零，而且局部可积，因为 $F(x)$ 与 $|x|$ 等价，故 $|X(x)|=O(|x|^{1-n})$。在范数球 $\{F(x)<r\}$ 上用欧氏散度定理计算

$$
 \int_{F(x)=r} X\cdot\nu\,dS
 =\frac{c}{r^n}\int_{F(x)=r}x\cdot\nu\,dS
 =cn\omega_F.
 \tag{53.14}
$$

这里 $\nu$ 是外欧氏单位法向。将散度分布在去掉小范数球的区域上积分分部，内边界法向与球外法向相反，故对紧支撑光滑测试函数，$\langle\operatorname{div}X,\eta\rangle=\lim_{\epsilon\downarrow0}\int_{F=\epsilon}\eta X\cdot\nu\,dS$。球面通量绝对值积分为 $|c|n\omega_F$（凸球上 $x\cdot\nu>0$），$\eta$ 在小球面均匀趋向 $\eta(0)$，于是

$$
 \operatorname{div}X=cn\omega_F\,\delta_0.
 \tag{53.15}
$$

该分布恒等式对向量场成立，未要求其产生的径向势函数本身在原点邻域属于 $W^{1,p}$。此处清楚区分了原点以外古典 $p$-调和、点通量的分布恒等式、以及 Sobolev Dirichlet 解三种性质。

## 习题

<div data-mb-exercise="ch53-ex01">

**练习 53.1。** 当 $n=3,p=2$ 时，取 $\omega_F$ 为单位范数球体积，$a=1,b=2$，求精确极小函数和环容量。

</div>

<div data-mb-exercise="ch53-ex02">

**练习 53.2。** 取 $n=p=2$，$a=1,b=e^2$。分别求 Lebesgue 容量和 BH 容量，并解释后者为何不依赖椭球的轴长比。

</div>

<div data-mb-exercise="ch53-ex03">

**练习 53.3。** 对 $n=4,p=3$，从 (53.10) 计算 $(a,b)=(1,4)$ 的容量；将内外半径同时扩大三倍，写出新容量，核对尺度律。

</div>

<div data-mb-exercise="ch53-ex04">

**练习 53.4。** 对 $n=3,p=2$，取 $g(r)=-1/r$，求它的径向通量常数和分布散度系数，注意符号。

</div>

<div data-mb-exercise="ch53-ex05">

**练习 53.5。** 对 $1<p<n$，证明外半径趋于无穷时 $g_{a,b}(r)$ 对每个 $r>a$ 收敛到 $1-(r/a)^\alpha$，其中 $\alpha=(p-n)/(p-1)$；核对相应的径向通量常数与容量极限。

</div>

[查看本章题解](SOLUTIONS.md#第五十三章)
