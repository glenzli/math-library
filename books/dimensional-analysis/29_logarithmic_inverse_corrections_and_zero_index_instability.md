# 第二十九章　逆尺度带对数时，怎样求下一项；主指数为零又为何完全不同

第二十二章求出了 $x^\alpha(\log x)^\gamma$ 的逆函数主项。本章保留下一阶：一个对数慢变化因子不仅让主逆尺度乘上一个对数幂，还会产生 $\log\log y/\log y$ 的相对修正。若原响应的正则变动指数恰为零，反函数反而对原函数很小的相对误差极为敏感；此时在对数坐标上微小的绝对偏差被指数映回原坐标。以下给出定量的三种情况。

## 29.1　正指数响应的对数坐标

设 $F$ 最终连续严格递增且
$$
 F(x)=K x^\alpha(\log x)^\gamma
    \left(1+\frac b{\log x}+o((\log x)^{-1})\right),
 \quad K>0,\quad\alpha>0,\quad \gamma,b\in\mathbb R .
 \tag{29.1}
$$
对充分大的 $y$（即处于上述最终单调区间的值域内），令
$$
 Y=\log(y/K),\qquad u=\log F^{-1}(y).
$$
由于 $F(x)\to\infty$，有 $Y,u\to\infty$。在正的乘法修正上取对数，使用 $\log(1+v)=v+O(v^2)$，得精确渐近方程
$$
 Y=\alpha u+\gamma\log u+\frac b u+o(1/u).
 \tag{29.2}
$$
这是一条关于数值的方程，不需原响应可导，更不需对原余项求导。

由 (29.2) 除以 $u$ 得 $u/Y\to1/\alpha$，再代回可得到第一项的对数表达式：
$$
 u=\frac{Y-\gamma\log Y+\gamma\log\alpha}{\alpha}+o(1).
 \tag{29.3}
$$
指数化后 $F^{-1}(y)\sim e^{Y/\alpha}(Y/\alpha)^{-\gamma/\alpha}$，与第二十二章一致。

## 29.2　主逆尺度之外的对数次项

**定理 29.1（带对数响应的第二项逆展开）。** 在 (29.1) 下，记 $A=\log(Y/\alpha)$、$u_0=(Y-\gamma A)/\alpha$。则
$$
 u=u_0+\frac{\gamma^2 A-\alpha b}{\alpha Y}+o(Y^{-1}),
 \tag{29.4}
$$
从而
$$
 F^{-1}(y)=
 \left(\frac yK\right)^{1/\alpha}
 \left(\frac Y\alpha\right)^{-\gamma/\alpha}
 \left[1+\frac{\gamma^2 A-\alpha b}{\alpha Y}
               +o(Y^{-1})\right].
 \tag{29.5}
$$

**证明。** (29.3) 表明 $u=u_0+\eta$、$\eta=o(1)$。于是
$$
 u=\frac Y\alpha\left(1-\frac{\gamma A}{Y}
                         +\frac{\alpha\eta}{Y}\right).
$$
由于 $A=O(\log Y)$，对数的二次误差为 $O((\log Y)^2/Y^2)=o(Y^{-1})$，且 $\eta/Y=o(Y^{-1})$。所以
$$
 \log u=A-\frac{\gamma A}{Y}+o(Y^{-1}),
 \qquad 1/u=\alpha/Y+o(Y^{-1}).
$$
代进 (29.2)，使用 $\alpha u_0+\gamma A=Y$ 得
$$
 0=\alpha\eta-\frac{\gamma^2 A}{Y}+\frac{\alpha b}{Y}
                         +o(Y^{-1}),
$$
即 (29.4)。将它指数化：$u-u_0=O(\log Y/Y)$ 的平方为 $o(Y^{-1})$，所以 $e^{u-u_0}=1+(u-u_0)+o(Y^{-1})$。而 $e^{u_0}=(y/K)^{1/\alpha}(Y/\alpha)^{-\gamma/\alpha}$，得到 (29.5)。证毕。

若 $\gamma\ne0$，相对次项中的主导部分为 $\gamma^2\log Y/(\alpha Y)$；接下来才是由常数 $b$ 与 $\log\alpha$ 决定的 $1/Y$ 尺度。若只把原函数中的 $1/\log x$ 直接换成 $1/\log y$，就会漏掉由重新求逆时 $\log u$ 再变化产生的 $\log\log y/\log y$ 项。

取 $F(x)=x\log x$，$\alpha=\gamma=1,b=0,K=1$，得
$$
 F^{-1}(y)=\frac{y}{\log y}
  \left(1+\frac{\log\log y}{\log y}
          +o((\log y)^{-1})\right).
$$
方程也可精确写作 $F^{-1}(y)=y/W(y)$，其中 $W$ 为满足 $W e^W=y$ 的正实反函数；(29.5) 无需预先使用 $W$ 函数的渐近级数。

## 29.3　指数零时必须保留对数坐标中的绝对误差

考虑一个无界但主指数为零的响应，
$$
 F(x)=K(\log x)^p
   \left(1+a(\log x)^{-\beta}
                       +o((\log x)^{-\beta})\right),
 \qquad K>0,\quad p>0,\quad\beta>0 ,
 \tag{29.6}
$$
仍假设最终连续严格递增，并在最终值域取反函数 $G$。设 $t=(y/K)^{1/p}$。在坐标 $u=\log x$ 中，响应等于 $Ku^p(1+a u^{-\beta}+o(u^{-\beta}))$，是正指数条件下的普通二项幂响应。因此可以直接应用上一章，而不用假设 $F$ 在原坐标有正指数。

**定理 29.2（零指数逆尺度的三种敏感情形）。** 对 (29.6)，
$$
 \log G(y)=t-\frac ap t^{1-\beta}+o(t^{1-\beta}),
 \qquad t=(y/K)^{1/p}.
 \tag{29.7}
$$
具体有：

- 若 $\beta>1$，则 $G(y)/e^t\to1$；
- 若 $\beta=1$，则 $G(y)/e^t\to e^{-a/p}$；
- 若 $0<\beta<1$ 且 $a\ne0$，则
  $\log(G(y)/e^t)\sim-(a/p)t^{1-\beta}$；所以 $a>0$ 时比值趋零，$a<0$ 时比值趋无穷。

**证明。** 在 $u$ 坐标应用 (28.2)，给 $u=t(1-(a/p)t^{-\beta}+o(t^{-\beta}))$。这就是 (29.7)。减去 $t$ 后即得到比值的对数：当 $\beta>1$ 时趋零，当 $\beta=1$ 时趋于 $-a/p$，当 $0<\beta<1$ 且系数非零时按所述带符号的幂发散；指数化即得各自结论。证毕。

如果 $0<\beta<1$ 且 $a=0$，只知 $\log(G(y)/e^t)=o(t^{1-\beta})$，不能断言比值趋一。即使对数误差比某个增长幂小，它还可能趋无穷。

例如 $F(x)=\log x+1$ 与 $F_0(x)=\log x$ 最终渐近等价，逆函数却分别为 $e^{y-1}$ 和 $e^y$，其比值恒为 $e^{-1}$ 而不趋一。又取 $F(x)=\log x+\sqrt{\log x}$，它也与 $\log x$ 渐近等价，但逆函数比 $e^y$ 小一个趋零的相对因子。这不与第二十二章的渐近逆替换律矛盾，后者需要严格正的正则变动指数。

## 29.4　对数型逆函数失去有限正则变动指数

**推论 29.3（零指数反演导致快速变动）。** 在 (29.6) 下，对任意固定 $\lambda>0$，
$$
 \lim_{y\to\infty}\frac{G(\lambda y)}{G(y)}
 =\begin{cases}+\infty,&\lambda>1,\\
 1,&\lambda=1,\\
 0,&0<\lambda<1 .
 \end{cases}
 \tag{29.8}
$$
特别地，$G$ 不具有有限实数的正则变动指数。

**证明。** (29.7) 给 $\log G(y)=t+o(t)$，而目标乘 $\lambda$ 时 $t$ 精确乘 $\lambda^{1/p}$。故
$$
 \log\frac{G(\lambda y)}{G(y)}
     =(\lambda^{1/p}-1)t+o(t).
$$
若 $\lambda\ne1$，领先系数非零，因 $t\to\infty$ 而发散到对应符号的无穷；若 $\lambda=1$，原比值恒一。有限正则变动指数应对每个正 $\lambda$ 给有限正数 $\lambda^\xi$，因此不可能满足 (29.8)。证毕。

这一区别也给误差传播的正确尺度：对 (29.1)，在对数坐标中的 $o(Y^{-1})$ 误差可以指数化为原尺度中的相对 $o(Y^{-1})$；对 (29.6)，只控制 $u/t-1\to0$ 并不足够，必须控制 $u-t$ 本身才有原逆尺度的比值结论。对数近似不是总能在返回原坐标后保持相同的精度等级。

## 习题

<div data-mb-exercise="ch29-ex01">

**29.1　带负对数幂的逆展开。** 令 $F(x)=x^2/\log x$，定义域取充分大，$Y=\log y$。使用 (29.5) 给出逆尺度直到相对 $1/Y$ 的精度。

</div>

<div data-mb-exercise="ch29-ex02">

**29.2　原响应中的常数对数修正。** 令 $F(x)=x(\log x+2)$，$Y=\log y$。求逆尺度的对数 $u$ 到误差 $o(1/Y)$，并给出 $F^{-1}(y)$ 的相同精度相对展开。

</div>

<div data-mb-exercise="ch29-ex03">

**29.3　精确的零指数临界例子。** 假设 $F(x)=4(\log x)^2(1+6/\log x)$ 最终严格递增，求它的精确反函数（充分大 $y$）与 $e^{\sqrt y/2}$ 的比值极限，用 (29.7) 复核。

</div>

<div data-mb-exercise="ch29-ex04">

**29.4　误差被指数放大。** 对 $F(x)=\log x+\sqrt{\log x}$，直接解关于 $\sqrt{\log x}$ 的二次方程，求 $\log F^{-1}(y)-y$ 的领先项及常数项，并比较 $F^{-1}(y)/e^y$。

</div>

<div data-mb-exercise="ch29-ex05">

**29.5　原修正系数为零仍不足以反演。** 给固定 $0<\beta<1$，任选 $\eta\in(\beta,1)$，取 $F(x)=\log x+(\log x)^{1-\eta}$。核对 (29.6) 以原 $\beta$ 表示时 $a=0$，但 $F^{-1}(y)/e^y$ 仍趋零；指出若仅使用 $o(t^{1-\beta})$ 不能推出什么结论。

</div>

[查看本章题解](SOLUTIONS.md#第二十九章)
