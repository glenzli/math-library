# 第八十四章　图像平均曲率流的倾角是否会继续变陡

高度图像的平均曲率流看起来像一个系数随斜率变化的热方程。若图像不断变陡，沿最陡方向的扩散系数就可能越来越小，因而单纯控制函数值并不足够。本章从法向的演化得到斜率自身的先验估计，再回到固定的水平坐标，检查两个描述如何吻合。这也使人能区分一个有效的梯度界和需要额外工作的全局光滑性定理。

## 84.1 法向本身也满足空间热演化

仍用第八十二章的 Euclidean 超曲面记号：$\partial_tF=Hn$，$A=g^{-1}h$，$H=\operatorname{tr}A$，$S=|h|^2$。在固定一点取空间正交标架 $\nabla_{e_i}e_j=0$，由 Weingarten 公式 $D_{e_i}n=-dF(Ae_i)$，
$$
 \begin{aligned}
 \Delta n&=-\sum_i D_{e_i}(dF(Ae_i))\\
         &=-dF\left(\sum_i(\nabla_{e_i}A)e_i\right)
                           -\sum_i h(e_i,Ae_i)n\\
         &=-dF(\nabla H)-Sn .
 \end{aligned}
$$
最后一步用了 Codazzi 的缩并和 $h(e_i,Ae_i)=|Ae_i|^2$。另一方面，由第八十二章的法向时间导数 $n_t=-dF(\nabla H)$（见第 82.1 节），得
$$
 (\partial_t-\Delta)n=Sn.
 \tag{84.1}
$$
对任意环境固定单位向量 $e$，令 $w=\langle n,e\rangle$，取内积即得 $(\partial_t-\Delta)w=Sw$。若 $w>0$，它的倒数 $v=w^{-1}$ 满足
$$
 \boxed{(\partial_t-\Delta)v=-Sv-\frac2v|\nabla v|^2.}
 \tag{84.2}
$$
证明只需要一般的链式法则：
$(\partial_t-\Delta)f(w)=f'(w)(\partial_t-\Delta)w-f''(w)|\nabla w|^2$，并代入 $f(w)=1/w$。也可把 $e$ 理解为平坦环境中的平行单位向量场；局部推导完全相同。若一个紧闭参数域上有正的倾角并一直使用纯法向参数化，(84.2) 就保证 $v$ 的最大值不增加，但在普通 Euclidean 环境中整个紧闭浸入并不可能处处朝某个方向为图像。因此下面明确选用周期图像而非偷偷假设这种封闭图像存在。

## 84.2 固定水平坐标时，漂移项恰好抵消

令 $\mathbb T^m=\mathbb R^m/\Lambda$ 为由全秩格子 $\Lambda$ 给出的平坦环面。设 $f(x,t)$ 是其上给定的光滑周期实函数，图像 $F_t(x)=(x,f(x,t))$ 浸入平坦积环境 $\mathbb T^m\times\mathbb R$。由 (80.5)，
$$
 f_t=\sum_{i,j}a^{ij}(Df)f_{ij},\qquad
 a^{ij}(p)=\delta_{ij}-\frac{p_i p_j}{1+|p|^2}.
 \tag{84.3}
$$
这个参数化的速度不是纯法向。写 $W=\sqrt{1+|Df|^2}$，向上法向 $n=(-Df,1)/W$，$g^{ij}=a^{ij}(Df)$。从 $(0,f_t)=Hn+dF(b)$ 的切向投影求得
$$
 g_{ij}b^j=f_t f_i,\qquad b^k=\frac{f_t f_k}{1+|Df|^2} .
$$
因此 (84.1) 在当前参数化中的时间导数多出 $D_b n$；对角度函数 $w$ 以及倒数 $v$，原来 $\partial_t-\Delta_g$ 的位置应换成 $\partial_t-\Delta_g-b^k\partial_k$。这是参数重排造成的漂移，而不是额外的法向速度。

直接由图像的 Gauss 分解取切向系数，
$$
 \Gamma^k_{ij}=g^{k\ell}\langle (0,f_{ij}), F_\ell\rangle
              =\frac{f_k f_{ij}}{1+|Df|^2}.
$$
故 $(g^{ij}\Gamma^k_{ij})=b^k$，其中用到了 (84.3)。对任意标量 $v$，$\Delta_g v =g^{ij}\partial_{ij}v-b^k\partial_k v$。取 $e$ 为竖直平行单位向量时，$w=1/W$、$v=W$，几何演化式 (84.2) 于是变成
$$
 \boxed{\left(\partial_t-a^{ij}(Df)\partial_{ij}\right)W
       =-SW-\frac2W g^{ij}(\partial_i W)(\partial_j W)\le0.}
 \tag{84.4}
$$
注意这个公式中最后的平方范数仍由图像诱导度量计算，而不是水平欧氏度量。

在任意紧的已有光滑时间段内，利用 $W-\epsilon t$ 的最大点反证即可得 $\max W(t)\le\max W(0)$。在该点 $D(W-\epsilon t)=0$，其空间 Hessian 半负定，与正定矩阵 $a$ 缩并非正，时间左导数非负，和方程左端严格小于零矛盾。故初始斜率上界 $M_0=\max|Df(0)|$ 给出
$$
 \max |Df(t)|\le M_0,\qquad
 \frac{1}{1+M_0^2}I\ \le a(Df(t))\le I .
 \tag{84.5}
$$
不需要事先知道统一抛物性才能应用这个反证；对给定的紧时间段，已有光滑解本来就具有有限斜率。这个不依赖时间段长度的最终梯度界保证主部不因梯度而退化，但本章没有据此跳过高阶正则性和延拓论证。

## 84.3 从固定坐标独立检查梯度最大原理

取空间偏导 $w_k=\partial_k f$，直接微分 (84.3)，
$$
 (w_k)_t=a^{ij}\partial_{ij}w_k+B^\ell\partial_\ell w_k,\qquad
 B^\ell=\sum_{i,j}\frac{\partial a^{ij}}{\partial p_\ell}(Df)f_{ij}.
 \tag{84.6}
$$
每个偏导分量共用同一套主系数和漂移。记 $q=\sum_k w_k^2$，乘积法则给
$$
 (\partial_t-a^{ij}\partial_{ij}-B^\ell\partial_\ell)q
        =-2\sum_{i,j,k} a^{ij}(\partial_i w_k)(\partial_j w_k)\le0.
 \tag{84.7}
$$
在最大点漂移项恰为零，右端非正，故最大值同样不增加。这一证明不使用法向演化公式，独立给出 (84.5) 的梯度部分。类似地，对任意固定的水平向量 $\xi$，$\xi\cdot Df$ 满足 (84.6) 的同一个线性方程，所以最大方向斜率不增、最小方向斜率不减。

## 84.4 两张图像之间的比较

设 $f,\tilde f$ 是同一平坦环面上的两个给定光滑解，写 $z=f-\tilde f$。相减给
$$
 z_t=a^{ij}(Df) z_{ij}+
         (a^{ij}(Df)-a^{ij}(D\tilde f))\tilde f_{ij}.
$$
对系数作线段积分展开，即
$$
 a^{ij}(Df)-a^{ij}(D\tilde f)
    =\sum_\ell\left(\int_0^1 \partial_{p_\ell}a^{ij}
                      (D\tilde f+\theta Dz)\,d\theta\right) z_\ell .
$$
于是 $z$ 又满足一个没有零阶项的线性抛物方程（系数由已知的两个解决定）。最大值与最小值原理给
$$
 \min_x z(x,0)\le z(x,t)\le\max_x z(x,0).
 \tag{84.8}
$$
若两解拥有相同初值，二者差初始为零，所以在共同光滑区间完全相同。这是光滑解的唯一性；并未通过一个先验比较就构造出光滑解。如果某坐标域具有侧边界而非周期，对于比较式还须保留相应的边界数据；此处周期性使我们不必扩展到边值问题。

## 习题

<div data-mb-exercise="ch84-ex01">

**练习 84.1。** 直接将 (84.2) 乘以 $2v$ 并使用平方的乘积规则，计算 $(\partial_t-\Delta)v^2$。说明其平方耗散系数，并在静态仿射平面上核对。

</div>

<div data-mb-exercise="ch84-ex02">

**练习 84.2。** 在图像坐标中计算偏导 $w_k$ 的漂移向量 $B^\ell$。若 $Df=0$ 的一点，求此时 $B$、主系数 $a$ 以及方程 (84.7) 的右端。

</div>

<div data-mb-exercise="ch84-ex03">

**练习 84.3。** 设两个周期图像在初始时刻满足 $f-\tilde f\ge c>0$。证明所有共同光滑时刻仍有同样的竖直间隔；再证明任一单独解的高度振幅 $\max f-\min f$ 不增加。为什么这些并不控制不同参数点之间的环境距离？

</div>

<div data-mb-exercise="ch84-ex04">

**练习 84.4。** 对水平周期为 $\ell$ 的一维图像，令 $w=f_x$。证明平均高度 $\ell^{-1}\int f\,dx$ 守恒，并精确计算 $\frac d{dt}\int w^2dx$。若初始 $|w|\le M_0$，用 $w$ 的零平均性及 Cauchy–Schwarz 证明
$$
 \int w(x,t)^2dx\le e^{-2t/((1+M_0^2)\ell^2)}\int w(x,0)^2dx .
$$
不需要求锐指数。

</div>

<div data-mb-exercise="ch84-ex05">

**练习 84.5。** 给定光滑周期初值 $f_0$，设解存在。固定水平平移 $h$，证明 $|f(x+h,t)-f(x,t)|$ 的空间最大值不增，并利用它给出另一条梯度界的证明。

</div>

[查看本章题解](SOLUTIONS.md#第八十四章)
