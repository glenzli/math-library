# 第八章　两端各有一个边界层，怎样把它们拼成一个近似

一条细杆内部受热与周围散热在大部分位置接近平衡，但两端被指定的温度未必等于当地的平衡温度。如果把微弱的沿杆扩散直接删去，微分方程降为代数关系，两端条件就没有地方可放。前几章关注输运造成的单侧薄层；这里改看扩散与反应的平衡，两端都可能有层。我们先求层宽，再用最大值原理给整个区间的误差，而不只是把两个指数形状画在解的旁边。

## 8.1　从扩散与反应的系数读出层宽

在长度 $L>0$ 的区间内取常数 $\kappa,r>0$，设 $-\kappa U''+rU=g$。用 $x=X/L$，把方程除以 $r$ 得到
$$
-\varepsilon^2u''+u=f,\qquad
\varepsilon=\frac{\sqrt{\kappa/r}}{L},\qquad
u(0)=a,\quad u(1)=b .
\tag{8.1}
$$
温度变量不必另缩放，$f(x)=g(Lx)/r$。若 $\varepsilon$ 小而不靠端点，去掉最高导数后只剩 $u=f$。端点修正 $w$ 应满足 $-\varepsilon^2w''+w=0$；把左端局部坐标改为 $y=x/\varepsilon$，方程成为 $-w_{yy}+w=0$，向内部衰减的支为 $e^{-y}$。右端同理用 $(1-x)/\varepsilon$。物理长度因此是 $\sqrt{\kappa/r}$，与第五章输运平衡得到的尺度不能混用。

## 8.2　先把边界值和内部残差分开

记 $\mathcal L_\varepsilon w=-\varepsilon^2w''+w$。下面取 $0<\varepsilon\le1$、$f\in C^2([0,1])$。

**命题 8.1（不依赖小参数的最大范数界）。** 若 $w$ 二阶连续可微，$\mathcal L_\varepsilon w=R$，则
$$
\|w\|_\infty\le\max\big\{|w(0)|,|w(1)|,\|R\|_\infty\big\}.
\tag{8.2}
$$

**证明。** 若最大值在内部且超过右边，则该点 $w''\le0$，所以 $R=w-\varepsilon^2w''\ge w>\|R\|_\infty$，矛盾。对 $-w$ 用同一论证给出相应最小值界。证毕。

**定理 8.2（两侧复合近似及误差）。** 令 $A=a-f(0), B=b-f(1)$，定义
$$
\zeta_0(x)=\frac{\sinh((1-x)/\varepsilon)}{\sinh(1/\varepsilon)},
\qquad
\zeta_1(x)=\frac{\sinh(x/\varepsilon)}{\sinh(1/\varepsilon)} .
$$
则满足精确端值的复合近似 $v=f+A\zeta_0+B\zeta_1$ 有
$$
\|u-v\|_\infty\le\varepsilon^2\|f''\|_\infty .
\tag{8.3}
$$
若用自然的单侧指数 $v_*=f+A e^{-x/\varepsilon}+B e^{-(1-x)/\varepsilon}$，则
$$
\|u-v_*\|_\infty
\le \max\{\varepsilon^2\|f''\|_\infty,\ e^{-1/\varepsilon}\max(|A|,|B|)\}.
\tag{8.4}
$$

**证明。** 两个 $\zeta$ 解齐次微分方程，边界值分别为 $(1,0),(0,1)$，故 $v$ 完全满足边界。$v$ 与 $v_*$ 都有 $\mathcal L_\varepsilon v=\mathcal L_\varepsilon v_*=f-\varepsilon^2 f''$。于是两个误差的残差都是 $\varepsilon^2 f''$；前者端点误差全零，后者在左、右端分别为 $-B e^{-1/\varepsilon}$、$-A e^{-1/\varepsilon}$。对两者分别用 (8.2) 即得。存在性可由常系数线性方程的初值解加一个齐次解校准右端：固定左端时，初速度的单位改变量对右端贡献 $\varepsilon\sinh(1/\varepsilon)\ne0$。唯一性由 (8.2) 对齐次零端值的差成立。证毕。

如果左端 $A=0$，左侧没有这项主层；如果两端都和外解相接，直接用 $f$ 的全区间误差已是 $O(\varepsilon^2)$。反过来，只要 $A$ 或 $B$ 为非零常数，$f$ 的一致误差由端值即知道不会趋零。离开两端后指数却会消失，这是两种不同的收敛。

## 8.3　先修正外解，再重新匹配边界

**命题 8.3（提高外解精度）。** 若 $f\in C^4$，令 $f_2=f+\varepsilon^2f''$，把两个层系数换为 $a-f_2(0),b-f_2(1)$。对
$$
v_2=f_2+(a-f_2(0))\zeta_0+(b-f_2(1))\zeta_1
$$
有 $\|u-v_2\|_\infty\le\varepsilon^4\|f^{(4)}\|_\infty$。

**证明。** 直接展开 $\mathcal L_\varepsilon(f+\varepsilon^2 f'')=f-\varepsilon^4 f^{(4)}$，层项不给残差。新的层系数确保端点误差为零。再用 (8.2) 得结论。若只添加 $\varepsilon^2 f''$ 却沿用旧边界系数，端点本身就可能留下二阶误差。证毕。

**例 8.4（二次热源）。** 取 $f(x)=x^2,a=0,b=1$。两端恰与外解一致，但外解不是精确解。此时 $f_2=x^2+2\varepsilon^2$，四阶导数为零，故 $u=x^2+2\varepsilon^2(1-\zeta_0-\zeta_1)$ 精确。两端的小修正虽只有二阶，却不能在追求四阶精度时省掉。

下一章把同一个层宽用在一个不同的问题上：给定有限条格线，怎样让插值在衰减最陡的地方也看得见这条曲线。

## 习题

<div data-mb-exercise="ch08-ex01">

**8.1** 对 $f(x)=2,a=0,b=3$，写精确解与单侧指数拼成的近似，并给出后者误差上界。

</div>

<div data-mb-exercise="ch08-ex02">

**8.2** 从例 8.4 的精确解计算中点误差 $u(1/2)-f(1/2)$，说明它为什么是正的而且至多 $2\varepsilon^2$。

</div>

<div data-mb-exercise="ch08-ex03">

**8.3** 对 $f=e^x,a=1,b=e$，给出不加层时的误差上界，并构造端点匹配的四阶近似。

</div>

<div data-mb-exercise="ch08-ex04">

**8.4** 若 $\kappa=3\cdot10^{-4},r=3,L=2$，求物理层宽、无量纲小参数，以及左层衰减到起点振幅的 $e^{-3}$ 时的物理距离。

</div>

<div data-mb-exercise="ch08-ex05">

**8.5** 若 $f=0,a=1,b=0$，证明 $u$ 在每个闭子区间 $[\eta,1]$（$0<\eta<1$）上一致趋零，但在全区间上不能一致趋零。

</div>

[习题解答](SOLUTIONS.md#第八章)
