# 第二十六章　已知响应的第二项渐近，为什么积分的第二项未必还是幂函数

第二十一至二十五章研究正则变动的主项、其积分和 Laplace 变换以及逆向恢复。主项的指数通常稳定，但更细的近似需要辨认第二尺度：累积过程可能使第二项变成对数，甚至被早期有限段形成的常数压过。本章在明确假设两项幂展开的条件下分类积分的第二项，并对缓慢的对数变化计算一次更细的修正。这里不从单独的正则变动定义声称能够得到任意二阶展开。

## 26.1　两项幂假设及其余项的基本积分界

设 $F$ 在 $[x_0,\infty)$ 上局部可积，$x_0>0$。取实常数 $\alpha,\gamma$ 满足 $\gamma<\alpha$，$c>0,d\in\mathbb R$，并假设
$$
 F(x)=c x^\alpha+d x^\gamma+r(x),\qquad
 r(x)=o(x^\gamma)\quad(x\to\infty).
 \tag{26.1}
$$
可将 $r$ 定义为这个等式的差，因而在整个定义区间局部可积。若写 $\gamma=\alpha-\beta$，则 $\beta>0$ 描述第二项相对于领先项衰减的额外幂率。$d$ 可以为零或为负；若为零，只说明在这个尺度的系数为零，不保证这是实际存在的下一非零项。

**引理 26.1（小余项的积分分类）。** 对局部可积的 $r(x)=o(x^\gamma)$，
$$
 \begin{cases}
 \int_{x_0}^x r(y)dy=o(x^{\gamma+1}),&\gamma>-1,\\
 \int_{x_0}^x r(y)dy=o(\log x),&\gamma=-1,\\
 \int_x^\infty r(y)dy=o(x^{\gamma+1}),&\gamma<-1.
 \end{cases}
 \tag{26.2}
$$
最后一种情形的尾积分绝对收敛。

**证明。** 给任意 $\epsilon>0$，存在 $X$，使 $y\ge X$ 时 $|r(y)|\le\epsilon y^\gamma$。若 $\gamma>-1$，把积分分为固定有限段及 $[X,x]$；有限段除以 $x^{\gamma+1}$ 趋零，后段绝对值除以该量不超过 $\epsilon/(\gamma+1)$。令 $\epsilon\downarrow0$ 即得。若 $\gamma=-1$，后段上界为 $\epsilon\log(x/X)$，除以 $\log x$ 并令 $\epsilon\downarrow0$，结论同理成立。若 $\gamma<-1$，则对 $x\ge X$，尾绝对积分不超过 $\epsilon x^{\gamma+1}/(-\gamma-1)$；这既保证收敛又给所述小余项。证毕。

这个结论允许 $r$ 改变符号。它所需的是点态的统一尾端小量条件，而不是余项的最终单调性或正性。

## 26.2　累计响应的三种第二尺度

记 $I(x)=\int_{x_0}^xF(y)dy$。先讨论领先项积分发散为幂的情况 $\alpha>-1$。

**定理 26.2（累计量的两项展开）。** 在 (26.1) 下，若 $\alpha>-1$，则

1. 若 $\gamma>-1$，
$$
 I(x)=\frac{c}{\alpha+1}x^{\alpha+1}
            +\frac{d}{\gamma+1}x^{\gamma+1}+o(x^{\gamma+1}).
 \tag{26.3}
$$
2. 若 $\gamma=-1$，
$$
 I(x)=\frac{c}{\alpha+1}x^{\alpha+1}
                    +d\log x+o(\log x).
 \tag{26.4}
$$
3. 若 $\gamma<-1$，则存在依赖整个响应的有限常数
$$
 C=-\frac{c}{\alpha+1}x_0^{\alpha+1}
                     +\int_{x_0}^\infty(F(y)-cy^\alpha)dy,
$$
并有
$$
 I(x)=\frac{c}{\alpha+1}x^{\alpha+1}
       +C-\frac{d}{-\gamma-1}x^{\gamma+1}+o(x^{\gamma+1}).
 \tag{26.5}
$$

**证明。** 将 (26.1) 逐项积分。若 $\gamma>-1$，固定下端产生的常数比 $x^{\gamma+1}$ 小，且引理 26.1 给余项，得 (26.3)。若 $\gamma=-1$，第二幂恰给 $\log(x/x_0)$，固定常数比 $\log x$ 小，再用余项界，得到 (26.4)。若 $\gamma<-1$，$G(y)=F(y)-cy^\alpha=dy^\gamma+r(y)$ 的尾部绝对可积。将 $\int_{x_0}^xG=\int_{x_0}^\infty G-\int_x^\infty G$，再对尾项逐项积分，用引理 26.1 得 (26.5)。证毕。

例如取 $F(x)=x^2+x^{-1}$，在 $x_0=1$ 时 $I=x^3/3+\log x-1/3$，第二项是对数而不是一个常量；若 $F(x)=x^2+x^{-2}$，则 $I=x^3/3+2/3-1/x$，第二尺度先出现常数，之后才是原修正幂积分给的衰减项。如果在 $[1,2]$ 内给后一函数叠加一个有界非负函数，只改变常数项而不改变其任何无穷远幂系数。这是仅知道远场数据不能决定累计量全部展开的一个严格障碍。

## 26.3　领先指数本身临界或尾积分有限时

**推论 26.3（临界与尾积分）。** 若 (26.1) 中 $\alpha=-1$，则 $\gamma< -1$，存在
$$
 C=-c\log x_0+\int_{x_0}^\infty(F(y)-c/y)dy,
$$
使
$$
 I(x)=c\log x+C-\frac{d}{-\gamma-1}x^{\gamma+1}
                    +o(x^{\gamma+1}).
 \tag{26.6}
$$
若 $\alpha<-1$，则尾积分绝对收敛，且
$$
 \int_x^\infty F(y)dy=
    \frac{c}{-\alpha-1}x^{\alpha+1}
    +\frac{d}{-\gamma-1}x^{\gamma+1}+o(x^{\gamma+1}).
 \tag{26.7}
$$

**证明。** 第一种情形将 $c/y$ 的积分单独写成 $c(\log x-\log x_0)$，剩余量尾部可积，按定理26.2 的第三种证明拆分总量与尾量即得。第二种情形的两幂本身都绝对可积，余项由引理 26.1 控制，逐项尾积分即得。证毕。

特别在领先指数 $\alpha<-1$ 时，若仍使用从 $x_0$ 积到 $x$ 的累计量，其主项已经是总积分常数，而 (26.7) 描述的是趋向这一常数的差。区分“累计量”与“未累计的剩余量”对尺度推断十分重要。

## 26.4　对数慢变化与相对误差的首项

现在换一种慢变化，不再假设两个由固定幂分开的尺度。令 $x_0>1$、$p\in\mathbb R$、$\alpha\ne-1$，考虑正函数
$$
 F(x)=x^\alpha(\log x)^p .
$$
取 $\kappa=\alpha+1$。

**定理 26.4（对数修正的积分展开）。** 若 $\kappa>0$，
$$
 \int_{x_0}^xF(y)dy
 =\frac{x^\kappa(\log x)^p}{\kappa}
    \left[1-\frac{p}{\kappa\log x}
                     +O((\log x)^{-2})\right].
 \tag{26.8}
$$
若 $\kappa<0$，
$$
 \int_x^\infty F(y)dy
 =\frac{x^\kappa(\log x)^p}{-\kappa}
    \left[1-\frac{p}{\kappa\log x}
                     +O((\log x)^{-2})\right].
 \tag{26.9}
$$

**证明。** 对累计积分作一次分部积分，
$$
 \int_{x_0}^x y^{\kappa-1}(\log y)^p dy
 =\frac{x^\kappa(\log x)^p}{\kappa}
 -\frac{x_0^\kappa(\log x_0)^p}{\kappa}
 -\frac p\kappa\int_{x_0}^x y^{\kappa-1}(\log y)^{p-1}dy .
$$
对最后的积分再次分部积分，给出第二项 $-p x^\kappa(\log x)^{p-1}/\kappa^2$，余量是固定初始项与常数乘 $\int_{x_0}^x y^{\kappa-1}(\log y)^{p-2}dy$。当 $\kappa>0$ 时，这个积分为 $O(x^\kappa(\log x)^{p-2})$：被积函数最终单调（当 $\kappa-1=0$ 时对数幂仍单调），且正则变动指数 $\kappa-1>-1$，故可用定理21.3。固定初始项也被这一增长尺度吸收，得到 (26.8)。若 $\kappa<0$，同样对尾积分分部积分两次，利用 $y^\kappa(\log y)^q\to0$ 对每个固定 $q$；剩余尾积分由定理21.3 的可积情形控制为 $O(x^\kappa(\log x)^{p-2})$。符号由尾的下端贡献决定，化为 (26.9)。证毕。

在 $\alpha=-1$，代换 $v=\log y$ 后可直接积分：$p\ne-1$ 时从 $x_0$ 累积给 $[(\log x)^{p+1}-(\log x_0)^{p+1}]/(p+1)$；$p=-1$ 时给 $\log\log x-\log\log x_0$。特别 $p<-1$ 时总积分有限。这个临界行为不能从 (26.8) 将 $\kappa$ 取近零来无条件得到，因为展开要求固定非零的 $\kappa$，误差常数可能随它变化。

## 习题

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 设 $F(x)=3x^{1/2}-2x^{-1/2}+o(x^{-1/2})$，求从固定正下端的累计量两项展开。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 若 $F(x)=x+2/x+o(1/x)$，能否由这一假设断言 $I(x)-x^2/2-2\log x$ 存在有限极限？构造反例。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** 从 $x_0=1$ 积分 $F(x)=2x^{-1}+3x^{-3}$，求累计常数和衰减修正。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 若 $F(x)=4x^{-2}+5x^{-4}+o(x^{-4})$，求尾积分两项，并比较其相对次阶系数。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 直接对 $\int_{e}^{x}y\log y\,dy$ 分部积分，核对 (26.8) 的相对修正；再计算 $\int_x^\infty y^{-2}\log y\,dy$ 核对 (26.9) 的符号。

</div>
