# 第四十三章　两个标记环面互相变形，最小可能的局部伸缩比为什么由仿射映射达到

如果只允许共形变形，某些环面无论怎样重新绘制也无法成为另一个具有不同标记的环面。现在放宽要求，允许局部圆被拉成椭圆，但希望每处的长短轴比尽可能小。上一章的极值长度可以把这个局部变形上界传递到任意给定斜率的闭曲线族，并在所有本原格方向中找到无法再减小的下界。本章证明从标记复平面格到另一份格的实线性映射恰好能够达到它，从而得到标记环面之间最优伸缩的精确公式，并说明改变格基标记为何会改变这一问题的答案。

## 43.1 从局部最大最小伸缩到曲线族畸变

设 $f:S\to S'$ 是定向保持的 $C^1$ 微分同胚，在两侧选择光滑背景共形度量。对每点 $x$，记导数相对于这两份度量的最大、最小奇异值为 $s_1(x)\ge s_2(x)>0$，面积 Jacobian 为 $s_1(x)s_2(x)$。定义

$$
K(f)=\sup_x\frac{s_1(x)}{s_2(x)}\in[1,\infty].
$$

这个比值对两背景共形尺度的更改不变，因为改变尺度只会让两个奇异值同时乘某个正常数。$K=1$ 表示各点导数均为保持定向的相似变换，即光滑共形情形；有限 $K$ 衡量最大椭圆畸变（拟共形伸缩比）。

对目标侧任意非负密度 $\rho$，定义源侧密度 $\widetilde\rho(x)=\rho(f(x))s_1(x)$。对任意源曲线 $\gamma$，点上最大奇异值上界给

$$
L_\rho(f\gamma)\le L_{\widetilde\rho}(\gamma).
$$

若 $K(f)<\infty$，用微分同胚的面积换元可得

$$
A_{\widetilde\rho}
=\int_S (\rho\circ f)^2s_1^2\,dA_0
\le K(f)\int_S(\rho\circ f)^2s_1s_2\,dA_0
=K(f)A_\rho .
$$

同时 $A_{\widetilde\rho}>0$，故它是源侧合法密度。对任意非空曲线族 $\mathcal C$，取遍其中曲线得到 $l_\rho(f\mathcal C)\le l_{\widetilde\rho}(\mathcal C)$，于是 $l_\rho(f\mathcal C)^2/A_\rho\le K(f)\operatorname{Ext}_S(\mathcal C)$。交换 $f$ 与 $f^{-1}$，后者的奇异值为 $s_2^{-1},s_1^{-1}$，故伸缩比相同。取极值得

$$
\boxed{
K(f)^{-1}\operatorname{Ext}_S(\mathcal C)
\le\operatorname{Ext}_{S'}(f\mathcal C)
\le K(f)\operatorname{Ext}_S(\mathcal C).
}
\tag{43.1}
$$

这里的证明在光滑微分同胚范围成立，已经足够求下面的最优光滑伸缩；推广至一般（非光滑）拟共形同胚需要其绝对连续性及测度换元定理的相应版本，本文不将这部分分析技术当作已证明。

## 43.2 固定标记的仿射映射是一种明确可选变形

令 $\tau,\sigma\in\mathbb H$，两环面分别记 $T_\tau,T_\sigma$，格基按 $(1,\tau)$、$(1,\sigma)$ 标记。考虑保持定向的光滑微分同胚，它在整数一次同调上把两基生成元逐一送到对应生成元，此谓保持标记。未标记的同胚可另行作整数基变换，暂不在本问题内。

实线性映射 $A_{\tau,\sigma}(x+y\tau)=x+y\sigma$（$x,y\in\mathbb R$）把第一格等变地送到第二格，因此下降为保持标记的定向平滑微分同胚。其面积行列式为 $\operatorname{Im}\sigma/\operatorname{Im}\tau>0$。任意实线性复平面映射可写作 $Az=az+b\bar z$，其中令 $A(1)=1$、$A(\tau)=\sigma$ 得

$$
a=\frac{\sigma-\bar\tau}{\tau-\bar\tau},\qquad
b=\frac{\tau-\sigma}{\tau-\bar\tau}.
\tag{43.2}
$$

两者满足 $|a|^2-|b|^2=\det A>0$。对单位复向量 $z=e^{i\theta}$，$|az+b\bar z|=|ae^{2i\theta}+b|$，最大、最小值分别为 $|a|+|b|$ 与 $|a|-|b|$，因为旋转 $\theta$ 可让两项同向或反向，三角不等式界可达到。因此这份仿射映射的全局伸缩比为

$$
\boxed{
K_{\mathrm{aff}}(\tau,\sigma)
=\frac{|a|+|b|}{|a|-|b|}
=\frac{|\sigma-\bar\tau|+|\sigma-\tau|}
{|\sigma-\bar\tau|-|\sigma-\tau|}.
}
\tag{43.3}
$$

分母严格正，因为 $\tau,\sigma$ 都在上半平面，两个平方长度之差为 $4\operatorname{Im}\tau\,\operatorname{Im}\sigma>0$。这一公式已构造出可实现的上界；接下来须证明在所有光滑保持标记的映射中它也是下界。

## 43.3 所有本原方向的极值长度提供尖锐下界

由[上一章](42_extremal_length_annulus_and_flat_torus.md)，闭曲线族在两个标记基下的极值长度为

$$
E_\tau(m,n)=\frac{|m+n\tau|^2}{\operatorname{Im}\tau},\qquad
E_\sigma(m,n)=\frac{|m+n\sigma|^2}{\operatorname{Im}\sigma}
\quad(\gcd(m,n)=1).
$$

若 $f$ 保持标记，则斜率 $(m,n)$ 的全部自由同伦曲线被送到目标上同一斜率的全部曲线（因为 $f$ 是微分同胚，且环面基本群为交换群，与一次同调相同）。应用 (43.1) 得 $E_\sigma(m,n)/E_\tau(m,n)\le K(f)$。另一方面，这比值正好可以用上一节构造的仿射变换 $A$ 表示。记 $v=m+n\tau$，则

$$
\frac{E_\sigma(m,n)}{E_\tau(m,n)}
=\frac{|Av|^2}{(\det A)|v|^2}.
\tag{43.4}
$$

虽然 $v$ 只遍历格点的本原方向，但这些方向在所有实直线方向中稠密：有理斜率稠密于实斜率，竖直方向也可逼近，再由可逆实线性变换 $(m,n)\mapsto m+n\tau$ 得到目标中的稠密方向。函数 $v\mapsto |Av|^2/|v|^2$ 在方向圆上连续，最大值为 $s_1(A)^2$（实对称正定矩阵 $A^TA$ 的 Rayleigh 商）。因此

$$
\sup_{\gcd(m,n)=1}\frac{E_\sigma(m,n)}{E_\tau(m,n)}
=\frac{s_1(A)^2}{\det A}
=\frac{s_1(A)}{s_2(A)}=K_{\mathrm{aff}}.
$$

若极大伸缩方向不是本原格方向，可能没有一条格斜率精确达到上确界，但稠密逼近已足以给出同样的下界。结合 $A$ 本身是一个合法候选，最后得到

$$
\boxed{
\inf_{\substack{f:T_\tau\to T_\sigma\\ f\text{ 光滑保持标记}}}K(f)
=K_{\mathrm{aff}}(\tau,\sigma).
}
\tag{43.5}
$$

此结果是最小伸缩比的精确求解，并且上确界由所有极值长度的比值确定。它不依赖事先假定仿射映射是最优的，也未从任何单条格方向推断全部二维伸缩。至于所有最优映射是否都只能是某些仿射形式，本章没有给出唯一性分类。

## 43.4 上半平面距离与标记的区别

令 $K=K_{\mathrm{aff}}$。由 (43.2)–(43.3)，

$$
\frac{K+K^{-1}}2
=\frac{|a|^2+|b|^2}{|a|^2-|b|^2}
=1+\frac{2|b|^2}{\det A}
=1+\frac{|\tau-\sigma|^2}{2\operatorname{Im}\tau\,\operatorname{Im}\sigma}.
\tag{43.6}
$$

右侧是上半平面双曲距离 $d_{\mathbb H}$ 的 $\cosh d_{\mathbb H}(\tau,\sigma)$（背景度量 $|dz|/\operatorname{Im}z$）。说明这个标准公式的由来：右侧在实 Möbius 变换 $z\mapsto(az+b)/(cz+d)$、$ad-bc>0$ 下不变，因为点差的模平方乘 $(ad-bc)^2/(|c\tau+d|^2|c\sigma+d|^2)$，虚部乘 $(ad-bc)/|cz+d|^2$，比值抵消。上半平面双曲度量也在这些变换下不变，由双曲测地线为与实轴正交的圆或直线，可将连接两点的测地线送到虚轴。在虚轴上取两点 $iy_1,iy_2$，距离是 $|\log(y_2/y_1)|$（直接沿轴积分，并用 $ds\ge |dy|/y$ 证明不可更短），右边为 $(y_2/y_1+y_1/y_2)/2$，恰为距离的双曲余弦。这验证一般公式。

由于 $K\ge1$，$\cosh(\log K)=(K+K^{-1})/2$，$\cosh$ 在非负轴严格递增，于是

$$
\boxed{\log K_{\mathrm{aff}}=d_{\mathbb H}(\tau,\sigma).}
\tag{43.7}
$$

若定义标记环面之间的伸缩距离为 $\frac12\inf_f\log K(f)$（Teichmüller 距离习惯中的因子），则由 (43.5) 它等于 $\frac12d_{\mathbb H}$。本文已对光滑映射建立最优公式；若将候选扩大到一般拟共形映射，使用其标准极值长度畸变定理可同样得到下界，而仿射映射仍给上界，这个扩展依赖一般正则性定理。

最后，一个区别标记的简单例子：取 $\tau=i,\sigma=i+1$。两份格作为复平面集合完全相同，因而未标记的复环面可取恒等共形映射，伸缩比一。然而保持标记要求将原 $i$ 方向送到 $1+i$，恒等映射不满足这个条件。公式 (43.3) 计算得

$$
K_{\mathrm{aff}}=\frac{\sqrt5+1}{\sqrt5-1}=\frac{3+\sqrt5}{2}>1.
$$

这里根号五来自 $|\sigma-\bar\tau|=|1+2i|$，另一长度为一。于是同一未标记曲面可以因选取不同的标记而有非零的标记伸缩距离。若研究未标记环面的空间，还应允许不同基的整数可逆变换，并在这些可能标记中再取最小；不能直接以某两个 $\tau,\sigma$ 的公式冒充未标记的距离。

## 习题

<div data-mb-exercise="ch43-ex01">

**练习 43.1。** 取 $\tau=i,\sigma=3i$。实际写出 $A$ 的实矩阵、奇异值、伸缩比以及 $\frac12\log K$；找出一条本原斜率的极值长度比恰好达到该伸缩比。

</div>

<div data-mb-exercise="ch43-ex02">

**练习 43.2。** 对 $\tau=2i,\sigma=i$，计算 $K_{\mathrm{aff}}$，并给出两个基本格方向的极值长度比分别是多少。为什么取比值上确界并不必总是来自竖直方向？

</div>

<div data-mb-exercise="ch43-ex03">

**练习 43.3。** 取 $\tau=i,\sigma=1+i$。由实线性矩阵 $A=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$ 的 $A^TA$ 直接求 $K_{\mathrm{aff}}$。任选斜率 $(1,1)$ 核对其极值长度比是否已达到精确最优下界。

</div>

<div data-mb-exercise="ch43-ex04">

**练习 43.4。** 证明一般保持定向光滑变形的局部伸缩比满足 $K(g\circ f)\le K(g)K(f)$，并核对由 (43.5) 的最优公式定义的标记伸缩距离满足三角不等式。

</div>

<div data-mb-exercise="ch43-ex05">

**练习 43.5。** 若 $\tau,\sigma$ 之间存在保持标记的共形微分同胚，分别利用 (43.3) 和斜率极值长度重建公式证明 $\tau=\sigma$。若取消保持标记条件，哪一部分推理不再成立？

</div>
