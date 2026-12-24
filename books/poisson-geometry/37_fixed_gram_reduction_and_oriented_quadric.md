# 第三十七章　锁定 Gram 数据后，剩余的圆周自由度怎样变成一张复二次曲面

给出位置、动量的长度与夹角以后，相空间中仍留下一整个有序正交二标架流形。在同一个定向平面里转动标架可以改变向量，却不改变有向面积。前一章的双纤维关系正预示着这个圆周方向的存在。本章将把限制在定 Gram 水平上的辛形式明确写出，擦去唯一的退化方向后识别为复射影二次曲面上的缩放 Fubini–Study 形式，从而能计算其辛体积。

## 37.1 固定 Gram 值，得到带一个圆周核的二形式

沿用[正则辛对偶](36_sl2_bivector_quotient_and_regular_dual_pair.md)。取正定 Gram 矩阵

$$
G=\begin{pmatrix}2a&b\\b&2c\end{pmatrix},
\qquad a>0,\quad \ell=\sqrt{4ac-b^2}>0.
$$

在 $g^{-1}(G)$ 上，每个相点唯一写作

$$
q=\alpha u,\qquad p=\beta u+\gamma v,\qquad
\alpha=\sqrt{2a},\quad
\beta=b/\alpha,\quad\gamma=\ell/\alpha,
$$

其中 $(u,v)\in V_2(\mathbb R^n)$ 为有序正交单位二标架。由此 $g^{-1}(G)$ 微分同胚于实 Stiefel 流形。因为 $\alpha,\beta,\gamma$ 均为常数，限制到该水平的二形式为

$$
\omega_G\big((\dot u,\dot v),(\widetilde u,\widetilde v)\big)
=\ell\,(\dot u\cdot\widetilde v-\widetilde u\cdot\dot v).
\tag{37.1}
$$

约束给出 $\dot u\perp u,\dot v\perp v,\dot u\cdot v+u\cdot\dot v=0$，因而可写成

$$
\dot u=\theta v+x,\qquad
\dot v=-\theta u+y,\qquad x,y\perp\operatorname{span}(u,v).
$$

带入 (37.1)，二形式只剩

$$
\omega_G((\theta,x,y),(\widetilde\theta,\widetilde x,\widetilde y))
=\ell(x\cdot\widetilde y-\widetilde x\cdot y).
\tag{37.2}
$$

所以它的核恰为一维，即在同一个定向平面内同步旋转 $(u,v)$ 的方向。这个核也等于上一章的 $\ker dg\cap\ker dL$，因为 $\ker dg$ 正是定 Gram 水平切空间、且 $L$ 在标架模型中只依赖定向平面。

## 37.2 约化后的有向二平面辛形式

令 $\pi:V_2(\mathbb R^n)\to\operatorname{Gr}_2^+(\mathbb R^n)$ 擦去标架、保留定向平面，它是正交二标架的自由右 $SO(2)$ 主丛。这个右作用在二形式 (37.1) 下保持不变，例如直接同时旋转标架及其导数、利用二维旋转行列式为一即可；同时形式对垂直切向量为零。所以在局部截面上拉回所得到的形式在交叠处一致，下降为 $\Omega_\ell$，满足 $\pi^*\Omega_\ell=\omega_G$。

式 (37.2) 的核没有额外方向，故 $\Omega_\ell$ 非退化。它闭，因为 $\omega_G$ 是闭形式的限制，且一个满射下沉映射的拉回在微分形式上是单射。于是得到辛约化

$$
(g^{-1}(G)/SO(2),\Omega_\ell)
\simeq (\operatorname{Gr}_2^+(\mathbb R^n),\Omega_\ell).
$$

这里写下的 $SO(2)$ 作用是经过正交化参数化后的右动作，在原来的 $Q$ 上对应满足 $T^{\mathsf T}GT=G$ 的 $SL(2,\mathbb R)$ 元素；它不是说任意列旋转都能保持任意给定的非圆 Gram 矩阵。

映射 $L$ 诱导该商到 $\|L\|=\ell$ 的简单双向量辛叶的微分同胚。对于目标的坐标 $L_{ij}$，其原 Hamilton 场与 Gram 各分量对易，故切于该水平，并可下降；下降形式的 Hamilton 方程与原形式限制在这些切向量上的等式一致，因而得到 (36.1) 的同一个括号。由坐标微分张成余切空间，可知两个辛形式一致。这说明约化并不是另构一张碰巧同胚的辛流形，而是取回正则对偶对另一边的真正辛叶。

## 37.3 复射影空间中的二次曲面

令

$$
\mathcal Q^{n-2}
=\{[z]\in\mathbb{CP}^{n-1}:z_1^2+\cdots+z_n^2=0\}.
$$

这是光滑的复二次曲面：其齐次方程的梯度 $2z$ 不在任何非零代表上消失，而微分也给射影图中的非退化单个复方程。用单位复代表

$$
z=\frac{u+iv}{\sqrt2}
$$

即可将有向二平面送到 $\mathcal Q^{n-2}$。转动正向标架只会把 $z$ 乘上复单位数，因而射影点与选基无关。反过来，任一单位代表 $z=(u+iv)/\sqrt2$ 满足复平方和为零，由其实、虚部分分别得到 $\|u\|^2=\|v\|^2$、$u\cdot v=0$，再用 $\|z\|^2=1$ 得两者皆为单位向量。改变单位代表的相位仅改变正向标架。两种构造在局部光滑截面上可互逆，故得到微分同胚。

为确定辛形式的比例，使用复单位球面的标准相位一形式

$$
\eta_z(w)=\operatorname{Im}\langle z,w\rangle_{\mathbb C},
$$

其中 Hermite 内积第一变量共轭线性。$d\eta(w,w')=2\operatorname{Im}\langle w,w'\rangle_{\mathbb C}$，且对球面切向量 $w$ 满足 $d\eta(iz,w)=-2\operatorname{Re}\langle z,w\rangle=0$。它在相位旋转下不变，所以下降至射影空间，定义这里的 Fubini–Study 形式 $\omega_{\mathrm{FS}}$。其归一化为 $\int_{\mathbb{CP}^1}\omega_{\mathrm{FS}}=2\pi$：在射影仿射坐标 $x+iy$ 中取规范单位代表 $(1,x+iy)/\sqrt{1+x^2+y^2}$，拉回 $\eta$ 等于 $(x\,dy-y\,dx)/(1+x^2+y^2)$，外微分为 $2\,dx\wedge dy/(1+x^2+y^2)^2$，极坐标积分为 $2\pi$。

在 Grassmannian 的水平切向量 $(x,y)$ 下，复切向量是 $(x+iy)/\sqrt2$，并与 $z$ Hermite 正交。故

$$
\omega_{\mathrm{FS}}\big((x,y),(\widetilde x,\widetilde y)\big)
=x\cdot\widetilde y-\widetilde x\cdot y.
$$

与 (37.2) 比较得到精确的缩放关系

$$
\boxed{\Omega_\ell=\ell\,\omega_{\mathrm{FS}}|_{\mathcal Q^{n-2}}.}
\tag{37.3}
$$

这也解释同样定向平面几何在 $\ell$ 不同时为何具有不同的辛面积尺度。

## 37.4 辛叶的精确总体积与三维校验

令 $d=n-2$，用复射影空间的整数上同调生成元 $h\in H^2(\mathbb{CP}^{n-1};\mathbb Z)$，取其在一条复射影直线上的积分为一。由归一化 $[\omega_{\mathrm{FS}}]=2\pi h$。利用超平面类的交数解释，$\int_{\mathcal Q^d}h^d=2$：可用 $d$ 个坐标超平面切至仅剩两个坐标的射影直线，在这条直线上方程为 $z_1^2+z_2^2=0$，恰有两个互异根；在两个点的仿射图中，二次曲面方程对直线坐标的导数非零，故相交横截，每个复交点贡献正一。因此使用复定向，

$$
\boxed{
\operatorname{Vol}_{\Omega_\ell}(\operatorname{Gr}_2^+(\mathbb R^n))
=\frac{1}{d!}\int_{\mathcal Q^d}\Omega_\ell^d
=\frac{2(2\pi\ell)^d}{d!}.}
\tag{37.4}
$$

当 $n=3$，用单位法向 $N=u\times v$ 识别 $\operatorname{Gr}_2^+(\mathbb R^3)\cong S^2$。若水平变化是 $x=sN,\,y=tN$，则 $\dot N=x\times v+u\times y=-su-tv$。因为 $(u,v)$ 是 $N$ 处球面的正向正交基，球面标准面积在两变化上的值就是 $s\tilde t-\tilde s t$。由 (37.2)，辛形式恰为 $\ell$ 倍单位球面积形式，故辛面积是 $4\pi\ell$，与 $d=1$ 的 (37.4) 一致。

若用角动量向量 $\boldsymbol j=\ell N$ 来画物理球面，则它的 Euclidean 面积为 $4\pi\ell^2$；辛面积只有 $4\pi\ell$，并非简单取该球面的诱导面积。这一差别在高维时仍应保留。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 取 Gram 系数 $(a,b,c)=(2,1,1)$，求标架表达式中的 $\alpha,\beta,\gamma,\ell$。若只改变 $a,b,c$ 而保持 $\ell$ 不变，这一水平的约化形式是否变化？

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 对 $n=4$，令 $u=e_1,v=e_2$。取两个切向变化 $(\dot u,\dot v)=(e_3,0)$ 和 $(\widetilde u,\widetilde v)=(0,e_3)$。分别用实约化形式和复 Fubini–Study 形式求值。将第二个变化改为 $(0,e_4)$ 时结果有何变化？

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 给定正定 $G$，固定二列 Gram 值的右列变换群为 $\{T\in SL(2,\mathbb R):T^{\mathsf T}GT=G\}$。用 $G^{1/2}$ 证明这一群共轭于 $SO(2)$，说明为何正定性是构造中的关键。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 求 $n=4$ 与 $n=5$ 时角动量长度 $\ell=3$ 的辛叶体积。解释这个体积为什么不是在 $\Lambda^2\mathbb R^n$ 中由 Euclidean 度量诱导的黎曼面积。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 在任意 $n\ge3$ 时固定一个有定向的三维线性子空间，考虑只位于该子空间内的有向二平面。证明得到一个嵌在辛叶内的辛二球面并求其辛面积；它在复二次曲面中对应怎样的子空间？

</div>

[查看本章题解](SOLUTIONS.md#第三十七章)
