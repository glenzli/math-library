# 第二十七章　一整块冰从一端加热，为什么融化厚度按时间的平方根增长

热源贴在冰的一端，并不是所有热量都立刻用来熔化新的材料。已经融化的那一层也要升温，而且随着它变厚，热量抵达冰水界面还要走更远的路。只用热扩散方程能算出温度，却还需要一条潜热收支关系决定界面速度。本章在最简单的单相平板模型里把两条关系合起来，精确算出平方根律的系数，并核算输入热量实际分到了哪里。

## 27.1　界面处的热流不等于边界供热

考虑半直线 $x\ge0$，参考熔点为 $T_m$。初始固体处处位于 $T_m$，左边界从 $t>0$ 起保持 $T_b>T_m$，温差记为 $\Delta=T_b-T_m$。液态占 $0<x<s(t)$，固态在右侧。假定导热系数 $\kappa>0$、体积热容量 $c>0$ 与体积潜热 $L>0$ 为常数，忽略相变造成的宏观体积变化与流体流动。将固侧保持熔点、因此没有固侧热流的理想化叫单相模型。设 $D=\kappa/c$，则
$$
  \begin{aligned}
    \partial_t T &= D\,\partial_x^2 T &&(0<x<s(t)),\\
    T(0,t)&=T_b,\qquad T(s(t),t)=T_m,\qquad s(0)=0 .
  \end{aligned}
$$
热流向正 $x$ 方向的有符号大小是 $q=-\kappa T_x$。界面每单位面积移动距离 $ds$ 需潜热 $L\,ds$，所以
$$
                          Ls'(t)=-\kappa T_x(s(t)^-,t).
\tag{27.1}
$$
重要的是，这里用的是液侧抵达界面的热流，而非直接用 $-\kappa T_x(0,t)$；中间有一层液体也参与储热。

## 27.2　相似解与唯一的相似参数

**定理 27.1（单相熔化的平方根前沿）。** 令 $\operatorname{erf} z=(2/\sqrt\pi)\int_0^z e^{-u^2}\,du$，$\mathrm{Ste}=c\Delta/L$。在平方根相似形式中存在唯一正参数 $\lambda$，满足
$$
             \sqrt\pi\,\lambda e^{\lambda^2}\operatorname{erf}\lambda
                              =\mathrm{Ste}.
\tag{27.2}
$$
对应前沿和温度为
$$
    s(t)=2\lambda\sqrt{Dt},\qquad
    T(x,t)=T_b-\Delta
        \frac{\operatorname{erf}(x/(2\sqrt{Dt}))}{\operatorname{erf}\lambda}.
\tag{27.3}
$$
它给出在 $t>0$ 的单相自由边界方程的一个解。

**证明。** 取 $s(t)=2\lambda\sqrt{Dt}$、$\eta=x/(2\sqrt{Dt})$，代入热方程使温度剖面 $F(\eta)$ 满足 $F''+2\eta F'=0$。因此 $F'$ 正比于 $e^{-\eta^2}$，用 $\eta=0,\lambda$ 的两个温度值确定 (27.3)。在界面，$-T_x=\Delta e^{-\lambda^2}/(\sqrt{\pi Dt}\operatorname{erf}\lambda)$，而 $s'(t)=\lambda\sqrt D/\sqrt t$；代入 (27.1) 并用 $\kappa/D=c$，正得 (27.2)。其左边对 $\lambda>0$ 连续严格增加，从零发散到正无穷，所以唯一解出 $\lambda$。初始时对任意固定 $x>0$，当 $t$ 足够小它仍在固侧且为 $T_m$。$\square$

当 $\mathrm{Ste}$ 很小，$\operatorname{erf}\lambda\sim2\lambda/\sqrt\pi$ 给 $\lambda\sim\sqrt{\mathrm{Ste}/2}$。说明主要热量用在潜热上时，平方根律继续成立，但前沿系数还会随供热温差的平方根缩小。这里只证明给定相似族里的唯一性，不借此声称任意初值的自由边界都具有相同轮廓。

## 27.3　用整块的焓独立核算输入

从初始固态熔点作基准，每单位边界面积在 $t$ 时储存的增量为
$$
           Q(t)=L s(t)+c\int_0^{s(t)}(T(x,t)-T_m)\,dx .
$$
对时间求导，移动上限的显热项因界面位于熔点而为零。由热方程与 (27.1)，
$$
          Q'(t)=Ls'(t)+\kappa[T_x(s(t)^-,t)-T_x(0,t)]
                               =-\kappa T_x(0,t).
\tag{27.4}
$$
此式区分了真正推进界面的热和给熔层升温的热。相似解的左端热流随 $t^{-1/2}$ 变化，在起始时发散但积分有限；由于熔层宽度趋零且温差有界，$Q(0)=0$，故累计输入正是 $Q(t)$。

## 习题

<div data-mb-exercise="ch27-ex01">

**27.1　相似温度从哪一个积分出现。** 不先写误差函数的名字。由 $\eta=x/(2\sqrt{Dt})$ 把热方程化成相似常微分方程，再从两端温度求出 $F'(\eta)$。

</div>

<div data-mb-exercise="ch27-ex02">

**27.2　小温差的下一项。** 将 (27.2) 展开到 $\lambda^4$，给出 $\lambda^2$ 到 $\mathrm{Ste}^2$ 的展开。

</div>

<div data-mb-exercise="ch27-ex03">

**27.3　深度加倍，时间是否也加倍。** 对同一材料与边界温度，从 (27.3) 求融化深度第一次达到 $a>0$ 的时刻，并比较 $a$ 和 $2a$ 对应的时间。

</div>

<div data-mb-exercise="ch27-ex04">

**27.4　总热量中有多大比例真的用于潜热。** 对相似解，计算 $-\kappa T_x(s(t)^-,t)$ 与 $-\kappa T_x(0,t)$ 的比；再求从时刻零至 $t$ 的累计潜热与总吸热之比。

</div>

<div data-mb-exercise="ch27-ex05">

**27.5　把时间原点向前挪是否改变初值。** 把 (27.3) 里的 $t$ 都替换成 $t+t_0$，其中 $t_0>0$。检查它对 $t>0$ 仍否满足热方程与 Stefan 条件，并说明它还能否描述“开始时整块固体都未熔化”。

</div>

[查看本章题解](SOLUTIONS.md#第二十七章)
