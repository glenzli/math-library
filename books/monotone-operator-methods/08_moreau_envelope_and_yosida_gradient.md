# 第八章　怎样把一个尖点磨平而不移动最小点

绝对值函数在原点拐弯，梯度在这里断了。可以换一个问题：从位置 $x$ 出发，允许先走到 $p$，把 $f(p)$ 和行走代价加起来，记录最低总价。把 $x$ 略微移开，原来选定的 $p$ 仍然可以参加比较；反过来，$p$ 处的次梯度又能给所有候选点统一定一个底价。两个比较合起来，正好算出新函数的梯度。

## 8.1 先保证整张空间上都有近端点

以下 $H$ 为实 Hilbert 空间。第三章的次微分定义 3.1 可原样用于 $H$：若 $f(p)<+\infty$，则 $g\in\partial f(p)$ 指 $f(z)\ge f(p)+\langle g,z-p\rangle$ 对所有 $z\in H$ 成立；若 $f(p)=+\infty$，则令 $\partial f(p)=\varnothing$。把两个点的次梯度不等式相加，仍能推出 $\partial f$ 的单调性。不过第三章曾用有限维紧性证明近端点存在，到了这里需要另证。

**命题 8.1（Hilbert 空间中的近端点）。** 若 $f:H\to(-\infty,+\infty]$ 闭、适当且凸，则对每个 $x\in H$ 和 $\lambda>0$，函数
$$
z\longmapsto f(z)+\frac{\|z-x\|^2}{2\lambda}
$$
取到有限最小值，且最小点唯一，记为 $p=\operatorname{prox}_{\lambda f}(x)$。它由 $(x-p)/\lambda\in\partial f(p)$ 刻画。

**证明。** 取 $a\in\operatorname{dom} f$。下半连续性给出 $r>0$，使 $\|z-a\|\le r$ 时 $f(z)\ge f(a)-1$。对球外的有效域点 $z$，用凸性比较 $a$、$z$ 及 $a+r(z-a)/\|z-a\|$，得到 $f(z)\ge f(a)-\|z-a\|/r$。合起来对全部 $z$ 有
$$
f(z)\ge f(a)-1-\frac{\|z-a\|}{r}.
$$
于是总价 $\Phi(z)=f(z)+\|z-x\|^2/(2\lambda)$ 有下界，又在 $a$ 处有限。记 $m=\inf_H\Phi\in\mathbb R$。对有效域中的 $u,v$，中点凸性加上平方恒等式给出
$$
m\le\Phi\!\left(\frac{u+v}{2}\right)
\le\frac{\Phi(u)+\Phi(v)}2-\frac{\|u-v\|^2}{8\lambda}.
$$
取 $\Phi(z_n)\to m$，可知 $(z_n)$ 为 Cauchy 列；其极限 $p$ 由下半连续性取到 $m$。同一估计用在两个最小点上，迫使它们重合。

对任意有效域点 $z$，比较 $p+t(z-p)$ 与 $p$：用凸性界住 $f$ 的增量，展开平方，再除以 $t>0$ 并令 $t\downarrow0$，得到
$$
0\le f(z)-f(p)+\frac{\langle p-x,z-p\rangle}{\lambda}.
$$
这对有效域外的点自动成立，故给出所需的次梯度。反过来，该次梯度不等式与平方项相加，给出 $\Phi(z)-\Phi(p)\ge\|z-p\|^2/(2\lambda)$，所以 $p$ 确是最小点。

**定义 8.2（Moreau 包络）。** 在命题 8.1 的条件下，对 $\lambda>0$，定义
$$
f_\lambda(x)=\min_{z\in H}\left(f(z)+\frac{\|z-x\|^2}{2\lambda}\right),
\qquad
g_\lambda(x)=\frac{x-\operatorname{prox}_{\lambda f}(x)}{\lambda}.
$$
$f_\lambda(x)$ 是最低总价，不只是近端点处的原目标值。即使 $f(x)=+\infty$，它也仍是有限实数。

## 8.2 两个总价界给出一个梯度

**定理 8.3（全空间光滑与余强单调性）。** 在定义 8.2 的条件下，$f_\lambda$ 是有限凸函数，且在 $H$ 上 Fréchet 可微，$\nabla f_\lambda=g_\lambda$。对一切 $x,y\in H$ 有
$$
0\le f_\lambda(y)-f_\lambda(x)-\langle g_\lambda(x),y-x\rangle
\le\frac{\|y-x\|^2}{2\lambda}. \tag{8.1}
$$
梯度满足
$$
\langle g_\lambda(x)-g_\lambda(y),x-y\rangle
\ge\lambda\|g_\lambda(x)-g_\lambda(y)\|^2, \tag{8.2}
$$
从而 $g_\lambda$ 是 $1/\lambda$-Lipschitz 的。式（8.2）也称 $\lambda$-余强单调性。

**证明。** 固定 $x$，记 $p=\operatorname{prox}_{\lambda f}(x)$、$g=g_\lambda(x)$。用 $p$ 作为 $y$ 的候选点，展开 $\|y-p\|^2$，得到式（8.1）的上界。对于下界，命题 8.1 给出 $g\in\partial f(p)$，故对所有 $z$ 有
$$
f(z)+\frac{\|y-z\|^2}{2\lambda}
\ge f(p)+\langle g,z-p\rangle+\frac{\|y-z\|^2}{2\lambda}.
$$
右边在 $z=y-\lambda g$ 处取到最小值 $f(p)+\langle g,y-p\rangle-\lambda\|g\|^2/2$。注意 $x-p=\lambda g$，把最小值改写成 $f_\lambda(x)+\langle g,y-x\rangle$，便得到下界。下界也是每个 $x$ 处的仿射支撑，且在 $y=x$ 处取等，所以 $f_\lambda$ 是这些仿射函数的上确界，因而凸。由余项上界除以 $\|y-x\|$，误差趋于零，得到 Fréchet 导数。

再令 $p_x=\operatorname{prox}_{\lambda f}(x)$、$p_y=\operatorname{prox}_{\lambda f}(y)$。从两个次梯度 $g_\lambda(x)\in\partial f(p_x)$、$g_\lambda(y)\in\partial f(p_y)$ 的单调性得到
$$
\langle g_\lambda(x)-g_\lambda(y),p_x-p_y\rangle\ge0.
$$
把 $x-y=p_x-p_y+\lambda(g_\lambda(x)-g_\lambda(y))$ 代入，即得（8.2）。若两梯度不同，再用 Cauchy–Schwarz 不等式并除以梯度差的范数，便得 Lipschitz 界；梯度相同的情形显然成立。

**命题 8.4（单调算子的 Yosida 正则化）。** 若 $A:H\rightrightarrows H$ 极大单调，记 $J_{\lambda A}=(I+\lambda A)^{-1}$，定义 $A_\lambda=(I-J_{\lambda A})/\lambda$。则 $A_\lambda$ 在全空间单值，满足式（8.2）中以 $A_\lambda$ 替换 $g_\lambda$ 所得的不等式，且 $A_\lambda(x)\in A(J_{\lambda A}x)$。当 $A=\partial f$ 时，$A_\lambda=\nabla f_\lambda$。

**证明。** Minty 定理 4.3 使 $J_{\lambda A}$ 在全空间单值。预解关系给出 $A_\lambda(x)\in A(J_{\lambda A}x)$；把它用于 $x,y$，沿用定理 8.3 的内积证明即可得到同一不等式。对 $\partial f$，命题 8.1 说明 $I+\lambda\partial f$ 满射，再用定理 4.3 得到极大单调性。其预解正是近端映射，故由定理 8.3 有 $A_\lambda=\nabla f_\lambda$。

一般单调关系没有给出一个势函数；命题 8.4 只保证一个单值 Lipschitz 算子。例如在 $\mathbb R^2$ 取 $A(x_1,x_2)=(-x_2,x_1)$。其单调内积恒为零，而 $I+\lambda A$ 可逆，所以它极大单调。由 $A^2=-I$ 得 $A_\lambda=(A+\lambda I)/(1+\lambda^2)$。它的矩阵不对称；若它是某个函数的梯度，该函数的二阶偏导连续，混合偏导必须相等，矛盾。

## 8.3 惩罚越来越大时，原问题能回来吗

**定理 8.5（点态恢复与最小点）。** 对命题 8.1 中的 $f$，每个 $x\in H$ 都有 $f_\lambda(x)\uparrow f(x)$ 当 $\lambda\downarrow0$，等式允许右边为 $+\infty$。每个固定 $\lambda>0$ 下，$f_\lambda$ 与 $f$ 的最小点集合相同，包括二者都不取到最小值的情形。

**证明。** $\lambda$ 越小，每个候选点的平方惩罚越大，所以最低总价单调上升。对 $f(x)<+\infty$，选候选点 $z=x$ 得 $f_\lambda(x)\le f(x)$。

现在假设包络的上升极限有限。由命题 8.1，任取一个近端点并用其指定的次梯度，可取得 $f$ 的全局仿射下界，记为 $f(z)\ge c+\langle b,z\rangle$。令 $p_\lambda=\operatorname{prox}_{\lambda f}(x)$、$d_\lambda=\|p_\lambda-x\|$，则
$$
f_\lambda(x)\ge
c+\langle b,x\rangle-\|b\|d_\lambda+\frac{d_\lambda^2}{2\lambda}
\ge c+\langle b,x\rangle+\frac{d_\lambda^2}{4\lambda}-\lambda\|b\|^2,
$$
最后一步是平方配方。上式和包络的有界性给出 $d_\lambda\to0$。由下半连续性以及 $f(p_\lambda)\le f_\lambda(x)$，得到
$$
f(x)\le\liminf_{\lambda\downarrow0} f(p_\lambda)
     \le\lim_{\lambda\downarrow0}f_\lambda(x).
$$
所以有限极限只能等于 $f(x)$。若包络的极限是 $+\infty$，前面的上界排除 $f(x)<+\infty$，结论仍成立。

最后，凸可微函数 $f_\lambda$ 的最小点恰是其梯度为零的点：必要性来自各方向的一阶导数，充分性直接取式（8.1）的下界。由定义 8.2，零梯度等价于 $x=\operatorname{prox}_{\lambda f}(x)$，再由命题 8.1 等价于 $0\in\partial f(x)$。这就是 $f$ 取最小值的条件。

**例题 8.6（磨掉绝对值的尖点）。** 取 $H=\mathbb R$、$f(t)=|t|$。求包络及其导数。

**解。** 当 $p>0$ 时次微分为 $\{1\}$，当 $p<0$ 时为 $\{-1\}$，当 $p=0$ 时为 $[-1,1]$。把这三种情形代入 $(x-p)/\lambda\in\partial f(p)$，得
$$
p=\begin{cases}
x+\lambda,&x<-\lambda,\\
0,&-\lambda\le x\le\lambda,\\
x-\lambda,&x>\lambda .
\end{cases}
$$
将 $p$ 代回总价，有
$$
f_\lambda(x)=\begin{cases}
x^2/(2\lambda),&|x|\le\lambda,\\
|x|-\lambda/2,&|x|>\lambda.
\end{cases}
$$
导数在中间一段为 $x/\lambda$，在左右外段分别为 $-1$、$1$。这是 Huber 型的拼接：一阶导数在连接处接得上，二阶导数却接不上。“光滑化”在此保证连续梯度，不等于无限可微。它也留下原来的最小点 $0$。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**8.1** 在 $\mathbb R$ 令 $f(t)=a t^2/2$，$a>0$。求近端点、包络和梯度的精确 Lipschitz 常数，比较它与 $1/\lambda$。

</div>

<div data-mb-exercise="ch08-ex02">

**8.2** 令 $C=[0,2]\times[-1,1]$，记 $\iota_C$ 为在 $C$ 上取 $0$、在其外取 $+\infty$ 的示性函数。求 $x=(3,-3)$ 处的 $(\iota_C)_\lambda$ 和梯度，并说明为何该例的全局梯度 Lipschitz 常数确为 $1/\lambda$。

</div>

<div data-mb-exercise="ch08-ex03">

**8.3** 在 $\mathbb R$ 取 $f(t)=\iota_{[0,\infty)}(t)+t$。求 $\operatorname{prox}_{\lambda f}$ 与 $f_\lambda$，分别验证 $x<0$、$x=0$、$x>0$ 时的恢复极限。

</div>

<div data-mb-exercise="ch08-ex04">

**8.4** 在 $\mathbb R$ 令 $f(t)=|t-3|+2$。计算参数 $\lambda=2$ 的包络在 $x=0,3,4,5,6$ 处的值及导数，找出最小点与不能二阶可微的点。

</div>

<div data-mb-exercise="ch08-ex05">

**8.5** 若 $f:H\to\mathbb R$ 闭、凸且为 $L$-Lipschitz，证明 $0\le f(x)-f_\lambda(x)\le\lambda L^2/2$。对 $f(t)=L|t|$，$L>0$，找出达到上界的全部 $x$。

</div>
