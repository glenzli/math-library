# 第二十九章　短时间的热流失如何分清圆角与尖角

想象一张纸片的轮廓起初是热的，周围是冷的，然后让温度在整个平面自由扩散。最早漏出的热量主要来自边沿，所以能量读数的第一项给出周长。但热源究竟贴着一条缓弯的弧，还是挤在折角附近，在再下一项里会留下不同迹象。本章把热流失写成上一章的重叠缺量乘一个 Gaussian 权重：曲线上的三次缺口变成时间的三半次项，矩形的二次缺口则变成时间的一次项。

## 29.1　把时间核变成平移平均

令
$$
G_t(z)=\frac{e^{-|z|^2/(4t)}}{4\pi t},\qquad t>0 .
$$
初始温度用 $\mathbf1_K$ 表示，整个平面没有挡板或固定温度边界，温度场为 $G_t*\mathbf1_K$。记仍留在 $K$ 内的热量为 $Q_K(t)=\int_K(G_t*\mathbf1_K)(x)\,dx$，记流失量 $H_K(t)=|K|-Q_K(t)$。因 $G_t$ 的全平面积分为一，换元后有
$$
H_K(t)=\int_K\int_{K^c}G_t(x-y)\,dy\,dx
=\int_{\mathbb R^2} G_t(z)\Delta_K(z)\,dz .
\tag{29.1}
$$
这和第二十七章的平移缺量公式共用同一个几何量，只是权重由长尾幂函数换成了短尾 Gaussian。在全局热场中 $H_K(t)$ 正好也是流到 $K^c$ 的热量，未涉及把 $K$ 的边固定成零度的热方程。

**定理 29.1（光滑正曲率平面凸体的热流失）。** 若 $K$ 边界为 $C^4$ 且曲率严格正，则
$$
H_K(t)=\frac{P(K)}{\sqrt\pi}\,\sqrt t
-\frac{t^{3/2}}{4\sqrt\pi}\int_{\partial K}\kappa^2\,d\ell
+O(t^{5/2})\qquad(t\downarrow0).
\tag{29.2}
$$

**证明。** 利用 $\Delta_K$ 是偶函数，极坐标在半圆方向取两份，于是 (29.1) 成为
$$
\frac{1}{2\pi t}\int_0^\infty e^{-r^2/(4t)}r
 \left(\int_0^\pi \Delta_K(ru_\theta)\,d\theta\right)dr .
$$
取上一章公式统一有效的小半径 $r_0$。其外的真实贡献受 $\Delta_K\le|K|$ 控制，为指数小量；把这里的有限次展开项再积分到无穷只引入另一份指数小量。区间内 (28.4) 的 $r$ 项、$r^3$ 项分别乘外面的 $r$，用
$$
\int_0^\infty r^2e^{-r^2/(4t)}\,dr=2\sqrt\pi\,t^{3/2},
\qquad
\int_0^\infty r^4e^{-r^2/(4t)}\,dr=12\sqrt\pi\,t^{5/2}.
$$
外面的 $1/(2\pi t)$ 和三次系数 $-1/24$ 一起给 (29.2) 的常数；余项 $O(r^5)$ 乘 $r$ 后积分，除以 $t$ 得 $O(t^{5/2})$。证毕。

在这一假设下没有正比于 $t$ 的项，因为光滑边缘的短弦缺口里没有平移的二次项。若在同周长的光滑正曲率凸形间比较，曲率能量满足 $\int_{\partial K}\kappa^2\,d\ell\ge4\pi^2/P(K)$，由总转角 $2\pi$ 和 Cauchy–Schwarz 给出，常曲率圆取等。因此即使所有形状最初的 $\sqrt t$ 系数一样，再下一项还可区分它们。

## 29.2　矩形的角怎样在时间一次项里留下痕迹

若 $K=[0,a]\times[0,b]$，一维 Gaussian 写为 $g_t(s)=e^{-s^2/(4t)}/\sqrt{4\pi t}$。由于核和矩形都分解，
$$
Q_K(t)=I_a(t) I_b(t),\qquad
I_a(t)=\int_{\mathbb R}(a-|s|)_+ g_t(s)\,ds .
$$
用 $\int|s|g_t(s)\,ds=2\sqrt{t/\pi}$，再加回 $|s|>a$ 处的负部，
$$
I_a(t)=a-2\sqrt{t/\pi}+R_a(t),\qquad
0\le R_a(t)\le 2\sqrt{t/\pi}\,e^{-a^2/(4t)} .
$$
这里界用的是 Gaussian 的一阶尾积分，并非在短边上把积分尾巴凭直觉截掉。将两式相乘，得
$$
H_K(t)=\frac{2(a+b)}{\sqrt\pi}\,\sqrt t-\frac4\pi t
+O\big(\sqrt t\,e^{-c/t}\big),\qquad c=\min(a^2,b^2)/4 .
\tag{29.3}
$$
矩形的系数还可从上一章方向平均的二次缺口算出，和乘积核的计算独立。它说明不能把光滑曲线的曲率积分直接换成集中在角上的曲率测度再平方。关于全平面中的一般多边形，另见 [van den Berg 与 Gittins 的原文](https://arxiv.org/abs/1504.04165)；这里用矩形的乘法结构独立算其常数。

## 29.3　相隔的两块在早期几乎各自漏热

令 $U,V$ 是两块有限面积集合，满足 $\operatorname{dist}(U,V)=d>0$。与非局部周长相同，被另一块吸收的热不能算作流出了并集；对称性给
$$
H_U(t)+H_V(t)-H_{U\cup V}(t)
=2\int_U\int_V G_t(x-y)\,dy\,dx
\le \frac{|U|\,|V|}{2\pi t}e^{-d^2/(4t)} .
\tag{29.4}
$$
因此固定间距时，小时间的每个代数幂次都看不到两块的相互作用，尽管真实热流并非严格可加。若间距本身随时间收缩到 $\sqrt t$ 量级，上界中的指数不再小，便不能用此前的可加结论。这个区别与分数周长互作用以幂律随间距衰减形成对照。

## 习题

<div data-mb-exercise="ch29-ex01" data-mb-answer="ch29-ex01-answer">

**练习 29.1。** 对初始温度为半平面指示函数的模型，直接用一维核积分求单位边界长度的漏热量，检验 $\sqrt t$ 项的常数。总热量无限，不能直接写成两个无限量相减。

</div>

<div data-mb-exercise="ch29-ex02" data-mb-answer="ch29-ex02-answer">

**练习 29.2。** 在半径 $R$ 的圆片上计算 (29.2) 的两项。再用核的尺度变换推出一般的 $H_{\lambda K}(t)=\lambda^2 H_K(t/\lambda^2)$，在圆片上核对两项都满足它。

</div>

<div data-mb-exercise="ch29-ex03" data-mb-answer="ch29-ex03-answer">

**练习 29.3。** 若热方程改成 $\partial_tT=d_x\partial_{xx}T+d_y\partial_{yy}T$，$d_x,d_y>0$，初始仍为轴向 $a\times b$ 矩形，求 $\sqrt t$ 项和 $t$ 项，不需要把矩形换成旋转后的形状。

</div>

<div data-mb-exercise="ch29-ex04" data-mb-answer="ch29-ex04-answer">

**练习 29.4。** 若 $U,V$ 还是有界正面积集合，所有内外跨集合点对距离至多 $D$，给 (29.4) 的差额另一个正的下界。为什么这和“每个代数幂次都可加”不矛盾？

</div>

<div data-mb-exercise="ch29-ex05" data-mb-answer="ch29-ex05-answer">

**练习 29.5。** 在不知道周长的条件下，用两个时间 $t,4t$ 的热损失构造 $\int_{\partial K}\kappa^2\,d\ell$ 的渐近估计，说明光滑正曲率情形的误差阶。若同一个估计式改用矩形的数据，它会怎样？

</div>
