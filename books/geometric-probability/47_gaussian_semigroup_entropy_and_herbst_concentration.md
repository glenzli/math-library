# 第四十七章　高斯半群、熵不等式与 Herbst 集中

一条高斯向量的长度、若干方向的最大读数、一个数据矩阵的最大伸长率，都不是线性读数。即便如此，只要把输入挪动一小段不会让输出跳很远，输出的波动就能像一维正态尾那样受到控制。本章用一个连续的“忘掉原位置”的过程推出高斯熵不等式，再说明它为什么能统一控制这类函数的尾部，而不附带维数倍数。

## 47.1 Ornstein–Uhlenbeck 高斯半群

记 $\gamma_d$ 为 $\mathbb R^d$ 上标准高斯律，$G\sim\gamma_d$。对 $t\ge0$，定义
$$
 P_t h(x)=\mathbb E h\!\left(e^{-t}x+\sqrt{1-e^{-2t}}\,G\right).
$$
若输入 $x$ 本身按 $\gamma_d$ 取、与 $G$ 独立，括号内仍服从 $\gamma_d$，于是 $\int P_t h\,d\gamma_d=\int h\,d\gamma_d$。两次独立掺入高斯噪声又可合并为一次，得到 $P_tP_s=P_{t+s}$。对于光滑有界函数，按 $x$ 求导给 $\nabla P_t h=e^{-t}P_t\nabla h$，二阶导同理有因子 $e^{-2t}$。

对有界且一、二阶导有界的光滑 $h$，在 $t>0$ 时求关于 $t$ 的导数，再对噪声项用高斯分部积分，得到
$$
 \partial_tP_t h=(\Delta-x\cdot\nabla)P_t h=:LP_t h .
 \tag{47.1}
$$
例如将括号内记为 $Y$，求导的噪声项含
$e^{-2t}(1-e^{-2t})^{-1/2}\mathbb E[G\cdot\nabla h(Y)]$，分部积分将后一个期望改写成 $\sqrt{1-e^{-2t}}\,\mathbb E\Delta h(Y)$；$x$ 项则直接变成 $-x\cdot\nabla P_t h$。同样由高斯密度的导数，可在积分中做
$$
 \int u\,Lv\,d\gamma_d=-\int\nabla u\cdot\nabla v\,d\gamma_d .
 \tag{47.2}
$$
这里对后面出现的有界光滑函数及其有界导数，可先取有界窗积分，再用高斯尾去掉外边界。

## 47.2 熵耗散与对数梯度估计

对正函数 $h$，令
$$
 \operatorname{Ent}_{\gamma_d}(h)
 =\int h\log h\,d\gamma_d
  -\left(\int h\,d\gamma_d\right)\log\!\left(\int h\,d\gamma_d\right).
$$
常数没有熵；这里衡量的是正函数相对其平均值偏离多少，并不是对某个未知参数的估计误差。

**定理 47.1（高斯对数 Sobolev 不等式）。** 若 $h$ 光滑、有界且有正常数下界，一、二阶导有界，则
$$
 \operatorname{Ent}_{\gamma_d}(h)
 \le\frac12\int \frac{\|\nabla h\|^2}{h}\,d\gamma_d .
 \tag{47.3}
$$

**证明。** 令 $h_t=P_t h$。平均值不变，且 $h_t(x)\to\int h\,d\gamma_d$；有界性和下界允许对 $h_t\log h_t$ 使用支配收敛。在有限正时刻由（47.1）、（47.2）求导，
$$
 \frac{d}{dt}\int h_t\log h_t\,d\gamma_d
   =\int(1+\log h_t)Lh_t\,d\gamma_d
   =-\int \frac{\|\nabla h_t\|^2}{h_t}\,d\gamma_d .
$$
对时间积分并取两端极限，左边的总下降量恰为 $\operatorname{Ent}_{\gamma_d}(h)$。在每个 $x$ 处，对 $P_t$ 中的概率平均使用带权的 Cauchy–Schwarz，
$$
 \frac{\|\nabla P_t h\|^2}{P_t h}
   =e^{-2t}\frac{\|P_t\nabla h\|^2}{P_t h}
   \le e^{-2t}P_t\!\left(\frac{\|\nabla h\|^2}{h}\right).
$$
对 $x$ 积分时 $P_t$ 可由不变性去掉，再对 $t$ 积分得到 $\int_0^\infty e^{-2t}dt=1/2$。

## 47.3 Herbst 论证与 Lipschitz 函数集中

实值函数 $f$ 称为 $K$-Lipschitz，若 $|f(x)-f(y)|\le K\|x-y\|$。这就是“单位输入移动至多改变多少输出”。若 $f$ 可微，此条件给 $\|\nabla f\|\le K$。

**定理 47.2（高斯 Lipschitz 集中）。** 对任意 $K$-Lipschitz 的实函数 $f$，
$$
 \mathbb E e^{s(f(G)-\mathbb E f(G))}
       \le e^{K^2s^2/2}\quad(s\in\mathbb R).
 \tag{47.4}
$$
若 $K>0$，对 $u>0$，向上或向下单侧偏离平均值至少 $u$ 的概率各至多为 $\exp(-u^2/(2K^2))$，双侧概率至多其两倍。

**证明。** 先设 $f$ 有界光滑、各所需导数有界。令 $A(s)=\log\mathbb E e^{s f(G)}$，在（47.3）置 $h=e^{sf}$。两边除以 $\mathbb E e^{s f(G)}$，得到 $sA'(s)-A(s)\le s^2K^2/2$。对 $s>0$，这等于 $(A(s)/s)'\le K^2/2$；从零积起，因 $A(s)/s\to A'(0)=\mathbb Ef(G)$，得到（47.4）。负的 $s$ 用 $-f$ 代入。

一般 $f$ 先截到 $[-C,C]$，再用光滑、非负、积分为一且支撑半径 $\varepsilon$ 的核卷积。截断及卷积都不增大 Lipschitz 常数，卷积与截断函数的一致误差至多 $K\varepsilon$。先令 $\varepsilon\downarrow0$，再令 $C\to\infty$。最后一步可用 $|f(x)|\le |f(0)|+K\|x\|$ 支配；标准高斯的 $\|G\|$ 有所有有限线性指数矩，故平均和各所需的指数期望都可传递到极限。利用 Markov 不等式并在 $s>0$ 中选 $s=u/K^2$，得到上尾；对 $-f$ 得下尾。若 $K=0$，函数常数，偏离概率就是零。

取 $f(x)=a\cdot x$，$K=\|a\|$ 时，变换（47.4）等号成立；因此不能在不加别的条件下统一缩小这个指数矩的尺度。下一章将 Lipschitz 常数读回方向集和矩阵本身。

## 习题

<div data-mb-exercise="ch47-ex01">

**练习 47.1。** 直接计算 $P_t x_j$ 和 $P_t(x_j^2-1)$。前者用哪个衰减因子，后者又用哪个？可直接代入 $P_t$，不必使用定理的有界性条件。

</div>

<div data-mb-exercise="ch47-ex02">

**练习 47.2。** 对 $h(x)=e^{b\cdot x}$，分别算（47.3）两边的积分，确认常数 $1/2$ 的取值。这里 $h$ 不有界，直接算两边即可，不必将它预先纳入定理的函数类。

</div>

<div data-mb-exercise="ch47-ex03">

**练习 47.3。** 给定有界光滑实函数 $f$，其一、二阶导有界。在（47.3）取 $h=1+\epsilon f$，对小 $\epsilon$ 展开到二阶，推出 $\operatorname{Var}(f(G))\le\mathbb E\|\nabla f(G)\|^2$。

</div>

<div data-mb-exercise="ch47-ex04">

**练习 47.4。** 若 $X=AG+b$，证明 $\|X\|$ 的 Lipschitz 常数可取矩阵 $A$ 的算子范数，并由 $\mathbb E\|X\|^2$ 给出一个可直接使用的上尾界。

</div>

<div data-mb-exercise="ch47-ex05">

**练习 47.5。** 令 $f(G)=\max_{1\le i\le d} G_i$。证明其 Lipschitz 常数可取 1，并给出一个概率至少 $1-\delta$ 的绕平均值的双侧波动界。为什么这里不需要对 $d$ 个坐标的上尾作并集界？

</div>
