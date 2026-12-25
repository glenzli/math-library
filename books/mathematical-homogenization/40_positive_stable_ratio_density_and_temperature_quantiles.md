# 第四十章　厚尾热阻的归一化温度除了均值与方差，还能写出完整的单点分布吗

上一章给出了有限个块的归一化温差的稳定比例极限及其协方差，但均值和方差不能告诉我们温度接近某个边界值的概率。本章用一个可直接计算的 Stieltjes 变换求两个独立正稳定变量之比的分布，从而得到任意内部位置的极限温度密度、分布函数和分位数。这个方法只针对两块比例；它不假定多个归一化稳定增量形成 Dirichlet 分布。

## 40.1　一个可由 Laplace 变换直接计算的有理式

设 $0<\alpha<1$，$X,Y$ 为独立的严格正、有限随机变量，并且
$$
 \mathbb Ee^{-tX}=e^{-c_1 t^\alpha},\qquad
 \mathbb Ee^{-tY}=e^{-c_2 t^\alpha},\qquad c_1,c_2>0.
$$
定义 $R=X/Y$、$P=X/(X+Y)=R/(1+R)$。两个尺度 $c_i$ 是 Laplace 指数系数，而不是 $X,Y$ 的有限均值（它们的均值都发散）。对任何实数 $z>0$，
$$
 \mathbb E\frac1{1+zR}
 =\mathbb E\frac{Y}{Y+zX}
 =\int_0^\infty \mathbb E[Ye^{-tY}]\,\mathbb E[e^{-tzX}]\,dt.
$$
非负积分可以先交换期望，并由第39.2节的指数加权微分方法得到
$\mathbb E[Ye^{-tY}]=c_2\alpha t^{\alpha-1}e^{-c_2t^\alpha}$。所以
$$
 \mathbb E\frac1{1+zR}
   =\int_0^\infty c_2\alpha t^{\alpha-1}
               e^{-(c_1 z^\alpha+c_2)t^\alpha}dt
   =\frac{c_2}{c_2+c_1 z^\alpha}.
 \tag{40.1}
$$
最后一步是关于 $t^\alpha$ 的简单积分。关键在于分子采用了 $Y$，于是对随机总和的倒数可以使用正 Laplace 积分，无须计算任一变量自身的密度。

把 (40.1) 中的 $z$ 替换为 $1/w$，乘上 $1/w$，可知 $R$ 的 Stieltjes 变换在 $w>0$ 为
$$
 G(w)=\mathbb E\frac1{w+R}
     =\frac{c_2 w^{\alpha-1}}{c_1+c_2 w^\alpha}.
 \tag{40.2}
$$
下文将这个式子解析延拓至 $\mathbb C\setminus(-\infty,0]$；幂函数使用主值支，辐角在 $(-\pi,\pi)$。对任何该割线平面内的紧集，分母 $w+r$ 在 $r\ge0$ 上与零有正距离，积分可逐点且局部一致控制，导数也如此，故左侧为解析函数。右侧同样解析：$w^\alpha$ 的辐角在 $(-\pi\alpha,\pi\alpha)$，不可能等于负实数 $-c_1/c_2$。由复分析恒等定理，(40.2) 在整个割线平面成立。

## 40.2　从 Stieltjes 变换复原稳定比值的密度

**定理 40.1（两个正稳定变量的比值密度）。** 在上述条件下，$R$ 在 $(0,\infty)$ 上具有密度
$$
 f_R(r)=\frac{\sin(\pi\alpha)}{\pi}
 \frac{c_1c_2 r^{\alpha-1}}
 {c_1^2+2c_1c_2 r^\alpha\cos(\pi\alpha)+c_2^2 r^{2\alpha}} .
 \tag{40.3}
$$

**证明。** 记 $R$ 的未知概率法为 $\mu$。对 $u>0,\ \varepsilon>0$，
$$
 -\frac1\pi\operatorname{Im}G(-u+i\varepsilon)
 =\int\frac{\varepsilon}{\pi[(r-u)^2+\varepsilon^2]}\,\mu(dr).
 \tag{40.4}
$$
右侧是 Cauchy 近似恒等核与 $\mu$ 的卷积。具体地，对任意连续且紧支撑于 $(0,\infty)$ 的测试函数 $\varphi$，延伸为全实轴上的零延拓，(40.4) 乘 $\varphi(u)$ 后在全实轴积分，由 Fubini 及近似恒等性质，极限为 $\int\varphi(r)\mu(dr)$。近似恒等性质来自核积分为一、任意固定 $\eta>0$ 时核在 $|r-u|>\eta$ 区域的质量趋零，加上 $\varphi$ 的一致连续性。

另一方面，由 (40.2) 的显式式子，随 $\varepsilon\downarrow0$，在 $u$ 的任一紧正区间上
$$
 G(-u+i\varepsilon)\longrightarrow
    -\frac{c_2 u^{\alpha-1} e^{i\pi\alpha}}
           {c_1+c_2 u^\alpha e^{i\pi\alpha}},
$$
且收敛一致，因为极限分母在该区间非零。取负虚部、除以 $\pi$，得到 (40.3)。因此对所有上述测试函数有 $\int\varphi\,d\mu=\int_0^\infty\varphi f_R\,dr$，即 $\mu$ 在开正半轴上恰有此密度。由于 $R$ 严格正且有限，那里包含全部概率质量，不遗漏边界原子。证毕。

密度分母可写成 $|c_1+c_2r^\alpha e^{i\pi\alpha}|^2>0$，且 $\sin(\pi\alpha)>0$。在 $r\downarrow0$ 时密度与 $r^{\alpha-1}$ 同阶，在 $r\uparrow\infty$ 时与 $r^{-1-\alpha}$ 同阶，所以两端可积。也可以通过下一节的分布函数直接核对密度归一化。

## 40.3　归一化比例的精确分布函数与分位数

写 $\theta=\pi\alpha\in(0,\pi)$。当 $r$ 从零增加到无穷，复数 $c_1+c_2r^\alpha e^{i\theta}$ 始终在开上半平面（起点在正实轴），其连续主辐角从 $0$ 增加到 $\theta$。对辐角求导即取对数导数的虚部，
$$
 \frac{d}{dr}\arg(c_1+c_2r^\alpha e^{i\theta})
 =\frac{\alpha c_1c_2 r^{\alpha-1}\sin\theta}
        {|c_1+c_2r^\alpha e^{i\theta}|^2}.
$$
结合 (40.3) 得
$$
 F_R(r)=\Pr(R\le r)
   =\frac1{\pi\alpha}\arg(c_1+c_2r^\alpha e^{i\pi\alpha}).
 \tag{40.5}
$$
这里使用连续的复数辐角而不是只取实数反正切的主值；在 $\alpha>1/2$ 时后者可能错误跳变。

**定理 40.2（稳定归一化比例）。** $P=R/(1+R)$ 的密度为
$$
 f_P(p)=\frac{\sin\theta}{\pi}\,
 \frac{c_1 c_2[p(1-p)]^{\alpha-1}}
 {c_1^2(1-p)^{2\alpha}+2c_1c_2[p(1-p)]^\alpha\cos\theta
                  +c_2^2p^{2\alpha}},
 \quad 0<p<1.
 \tag{40.6}
$$
其分位数函数（$0<q<1$）为
$$
 F_P^{-1}(q)=\frac{h(q)}{1+h(q)},\qquad
 h(q)=\left[\frac{c_1\sin(q\theta)}
                    {c_2\sin((1-q)\theta)}\right]^{1/\alpha}.
 \tag{40.7}
$$

**证明。** $r=p/(1-p)$，$dr/dp=(1-p)^{-2}$，代 (40.3) 并将分子分母同乘 $(1-p)^{2\alpha}$，得 (40.6)。由于密度严格正，分位数唯一。令 $F_R(r)=q$，由 (40.5)，旋转复数 $c_1+c_2r^\alpha e^{i\theta}$ 角度 $-q\theta$ 后虚部为零，从而
$-c_1\sin(q\theta)+c_2r^\alpha\sin((1-q)\theta)=0$，得到 $r=h(q)$。此时旋转后实部为
$c_1\sin\theta/\sin((1-q)\theta)>0$，所以不是辐角相差 $\pi$ 的伪解。对 $r$ 作归一化变换得到公式。证毕。

例如中位数满足
$$
 \operatorname{med}(P)=\frac{(c_1/c_2)^{1/\alpha}}{1+(c_1/c_2)^{1/\alpha}}.
 \tag{40.8}
$$
而由定理39.2，其均值是 $c_1/(c_1+c_2)$。对于 $\alpha<1$，二者通常不同。

## 40.4　回到随机热阻中的温差读数

在第39.1节的两块划分 $[0,x],[x,1]$ 中，$c_1=c_\alpha x$、$c_2=c_\alpha(1-x)$。固定 $0<x<1$，由定理39.1，有限层归一化温度 $U_n(x)$ 依分布趋于 $P$，且对 $p\in(0,1)$，因为极限无原子，$\Pr(U_n(x)\le p)\to F_P(p)$。若 $\alpha=1/2$、$x=1/2$，(40.6) 恰化为
$$
 f_P(p)=\frac1{\pi\sqrt{p(1-p)}},
 \tag{40.9}
$$
即反正弦密度。其分位数 $F_P^{-1}(q)=\sin^2(\pi q/2)$，例如中间一半概率位于 $[(2-\sqrt2)/4,(2+\sqrt2)/4]$，并非集中于温度直线的中点。若 $x$ 不等于 $1/2$，即使仍然取 $\alpha=1/2$，(40.6) 的分母也不能约掉成为同一个反正弦密度。

最后，将任意两个固定读数之间的温差合并为一块，剩余部分合并为另一块，两者仍独立稳定（由 Laplace 变换乘法）。因此上述公式同样适合任意固定子区间的归一化热阻比例，只需把 $x$ 替换为区间长度。它解决的是每次两块合并后的单比例分布，不能单独恢复三个以上原块的完整联合密度。下一章将直接构造包含全部空间读数的随机测度。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 不经过 Stieltjes 反演，直接由 Laplace 积分证明 (40.1)。把 $z$ 换成 $1$，恢复 $\mathbb EP$。

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 将 (40.3) 分别对 $r\downarrow0$、$r\uparrow\infty$ 求首项。利用右端尾部得到 $R$ 的非负阶矩 $\mathbb ER^b$ 有限的准确范围（$b\ge0$）。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 令 $\alpha=1/2$，保留任意 $c_1,c_2$，写出 $P$ 的密度及中位数。对 $c_1=c_2$ 核对 (40.9) 的方差。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 在 $\alpha=1/2$ 的随机层模型中取 $x=1/4$。求极限温度 $P$ 的中位数，以及 $\Pr(P\le1/2)$。比较中位数与几何位置 $x$。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 由 Laplace 变换证明 $R$ 的分布依赖尺度比 $c_1/c_2$ 而非共同尺度。再证明固定 $\alpha$ 时，尺度比严格增加将使 $P$ 的所有内部概率分位数严格增加。

</div>
