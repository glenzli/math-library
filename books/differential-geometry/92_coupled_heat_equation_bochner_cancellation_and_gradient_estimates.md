# 第九十二章　当空间本身也在 Ricci 流下变化，热方程的梯度为何反而容易控制

静态黎曼流形上的 Bochner 恒等式表明，热方程中的梯度演化认识到 Ricci 曲率。当空间度量随时间改变时，测量同一个微分的长度也会产生额外项。若度量恰好满足 Ricci 流，这两个 Ricci 项完全抵消。于是即使没有曲率符号假设，已有光滑 Ricci 流上的正向热方程也具有特别清晰的梯度估计。

## 92.1 运动度量中的 Bochner 计算

设 $M$ 非空紧闭，$g(t)$ 为一个光滑度量族。记 $L=\partial_t-\Delta_{g(t)}$、$h=\partial_tg$。对任意光滑实函数 $u(x,t)$，由逆度量的变分
$$
 \partial_t|\nabla u|^2
   =-h(\nabla u,\nabla u)+2\langle\nabla u,\nabla u_t\rangle .
$$
第三十章的 Bochner 恒等式在每个固定时刻作用于 $u$：
$$
 \Delta|\nabla u|^2
  =2|\nabla^2u|^2+2\langle\nabla u,\nabla\Delta u\rangle
                        +2\operatorname{Ric}(\nabla u,\nabla u).
$$
二式相减，没有交换时间导数与空间联络的必要，得到
$$
 L|\nabla u|^2
   =2\langle\nabla u,\nabla Lu\rangle-2|\nabla^2u|^2
                         -(h+2\operatorname{Ric})(\nabla u,\nabla u).
 \tag{92.1}
$$
这里的最后一项来自两种独立效应。现在若 $g_t=-2\operatorname{Ric}$，同时 $u_t=\Delta_{g(t)}u$，恰好消去最后一项：
$$
 \boxed{(\partial_t-\Delta)|\nabla u|^2=-2|\nabla^2u|^2.}
 \tag{92.2}
$$
因此在这个联立系统中，非正 Ricci 的方向并不会在梯度演化中留下额外的正反应项。更一般地，若 $h+2\operatorname{Ric}\ge0$ 作为二次型成立，梯度平方依然是热方程的次解，但不一定满足精确等式。

沿给定 Ricci 流，若初始梯度范数上界为 $M_0$，标量最大值原理立即给 $\sup_M|\nabla u(t)|\le M_0$。这一上界使用的是各自时刻的度量；如果改用初始度量测量全部梯度，就不能直接援引 (92.2)。

## 92.2 从函数振幅也能得到梯度界

从热方程及乘积规则得 $L(u^2)=-2|\nabla u|^2$。令正向时间从 $0$ 开始，则 (92.2) 给
$$
 L\left(t|\nabla u|^2+\tfrac12u^2\right)
             =-2t|\nabla^2u|^2\le0.
$$
由最大值原理，在 $t>0$ 上
$$
 t|\nabla u(x,t)|^2+\tfrac12u(x,t)^2
               \le\tfrac12\sup_Mu(x,0)^2.
 \tag{92.3}
$$
将 $u$ 换为 $u-c$，其中 $c$ 为常数，不改变热方程与梯度。若取 $c$ 为初始最大和最小值的中点，并记初时振幅为 $\omega=\max u(0)-\min u(0)$，则
$$
 |\nabla u(x,t)|\le\frac{\omega}{\sqrt{8t}} .
 \tag{92.4}
$$
所以即便不使用初值的梯度上界，也能用初始函数值振幅给出后续的空间梯度估计。证明不要求流形有非负曲率，但只在给定光滑 Ricci 流与光滑热解的时间范围内成立。

## 92.3 对正热解，使用梯度平方除以函数值

设 $u>0$，其初值严格正。给定紧闭流上的最大值原理仍保证正初始最小值作为后续下界。记 $q=|\nabla u|^2/u$。由 $Lu=0$、(92.2) 和乘积链式公式，
$$
 L(u^{-1})=-2u^{-3}|\nabla u|^2,\qquad
 \nabla(u^{-1})=-u^{-2}\nabla u .
$$
于是
$$
 \begin{aligned}
 Lq&=-\frac{2|\nabla^2u|^2}{u}
       -\frac{2|\nabla u|^4}{u^3}
       +\frac{4\nabla^2u(\nabla u,\nabla u)}{u^2}\\
   &=-\frac2u\left|\nabla^2u-u^{-1}du\otimes du\right|^2 .
 \end{aligned}
$$
也就是
$$
 \boxed{Lq=-2u|\nabla^2\log u|^2.}
 \tag{92.5}
$$
一般不能把对 $\log u$ 的梯度估计等同于对 $u$ 本身的梯度估计，因为 $u$ 若很小，除法会放大相同的绝对误差。式 (92.5) 则为正解提供与其相对变化率直接相关的量。

若 $0<u\le A$，其中 $A=\max_Mu(0)>0$，考虑 $\phi=u\log(A/u)$。对单变量函数 $\Phi(v)=v\log(A/v)$，有 $\Phi''(v)=-1/v$，故 $L\phi=|\nabla u|^2/u=q$。因此
$$
 L(tq-\phi)=-2tu|\nabla^2\log u|^2\le0.
$$
初时 $tq-\phi=-\phi\le0$，最大值原理推出
$$
 \boxed{t|\nabla\log u|^2\le\log(A/u).}
 \tag{92.6}
$$
这是联立 Ricci 流和热方程上的 Hamilton 型正热解梯度上界。它没有对所有正函数成立；其推导使用了正向热演化来构造抵消项。

## 92.4 从梯度变成同一时刻的空间比较

设 $M$ 连通，固定某个正时间 $t$。令 $z=\log(A/u)\ge0$，(92.6) 即给 $|\nabla z|^2\le z/t$。若直接给 $\sqrt z$ 求导，在 $z=0$ 的点会遇到不必要的除零问题。于是先取 $\epsilon>0$，
$$
 |\nabla\sqrt{z+\epsilon}|^2
    =\frac{|\nabla z|^2}{4(z+\epsilon)}
       \le\frac{1}{4t}.
$$
沿任意连接 $x,y$ 的分段光滑路径，在当前 $g(t)$ 下积分该梯度界，再对路径长度取下确界，最后令 $\epsilon\downarrow0$，得到
$$
 \left|\sqrt{\log(A/u(x,t))}-\sqrt{\log(A/u(y,t))}\right|
                          \le\frac{d_{g(t)}(x,y)}{2\sqrt t}.
 \tag{92.7}
$$
例如若在某点 $x$ 有 $u(x,t)=A$，则 $u(y,t)\ge A\exp(-d_{g(t)}(x,y)^2/(4t))$。对于实用比较，即使当前最大值小于 $A$，也可直接保留 (92.7) 中 $x$ 处已知的正误差。这是同一时刻的空间变化控制，并不自动给出两个相隔不同时刻的时空 Harnack 不等式。

## 习题

<div data-mb-exercise="ch92-ex01">

**练习 92.1。** 若度量族满足 $\partial_tg+2\operatorname{Ric}\ge0$，而 $u$ 为光滑热解，证明 (92.3)、(92.4) 仍成立。指出与精确 Ricci 流情形相比梯度平方演化多出的项具有何种符号。

</div>

<div data-mb-exercise="ch92-ex02">

**练习 92.2。** 在半径平方 $r(t)^2=r_0^2-2(n-1)t>0$ 的缩小 $n$ 维圆球上（$n\ge2$），取单位球的第一坐标函数 $\omega_1$（满足 $\Delta_{\mathrm{unit}}\omega_1=-n\omega_1$）。求初值 $\omega_1$ 的热解幅度，并直接核对 (92.2)。

</div>

<div data-mb-exercise="ch92-ex03">

**练习 92.3。** 设 $u$ 为 Ricci 流上任意正热解，证明 $\max_M|\nabla u|^2/u$ 不增加。若在某个时刻 $\nabla^2\log u=0$ 处处成立，且 $M$ 紧闭连通，证明该时刻 $u$ 为空间常数。

</div>

<div data-mb-exercise="ch92-ex04">

**练习 92.4。** 对平坦圆周上的静止度量，取 $u(x,t)=1+\epsilon e^{-t}\cos x$，$0<\epsilon<1$。直接核对它满足热方程，写出 (92.6) 两端的具体函数表达式，并说明 $\epsilon<1$ 如何保证所有除法和对数合法。

</div>

<div data-mb-exercise="ch92-ex05">

**练习 92.5。** 若已知正热解在某个正时刻 $t$、某点 $x$ 满足 $u(x,t)\ge A e^{-\eta^2}$，其中 $\eta\ge0$、$A=\max u(0)$，由 (92.7) 导出半径为 $r$ 的当前度量球内所有点的明确正下界。

</div>

[查看本章题解](SOLUTIONS.md#第九十二章)
