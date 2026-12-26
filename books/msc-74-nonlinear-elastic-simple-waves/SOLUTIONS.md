# 习题解答

## 第一章

<div data-mb-solution="ch01-sol01" data-mb-for="ch01-ex01">

**1.1** 因 $\sigma'(w)=4$，有 $c=2,h(w)=2w$。两不变量为 $R_+=v+2w,R_-=v-2w$，输运方程分别具有速度 $-2$、$2$。因此给定初值对应
$$
R_+(x,t)=\cos(x+2t),\qquad R_-(x,t)=\sin(x-2t).
$$
反变换给
$$
w(x,t)=\tfrac14[\cos(x+2t)-\sin(x-2t)],\qquad
v(x,t)=\tfrac12[\cos(x+2t)+\sin(x-2t)].
$$
代入两线性输运式即可核对，由定理 1.2 反向部分知原方程也满足。

</div>

<div data-mb-solution="ch01-sol02" data-mb-for="ch01-ex02">

**1.2** 这里 $\sigma'=1+w^2>0$，所以特征值为 $\pm\sqrt{1+w^2}$。以 $0$ 作参考时，
$$
h(w)=\int_0^w\sqrt{1+a^2}\,da .
$$
其导数处处严格正，故 $h$ 严格递增而有逆；且由于 $\sqrt{1+a^2}\ge1$，$h$ 在实轴两端分别趋向正、负无穷，故逆定义域也是全实轴。以 $w_*=1$ 作为常值状态时，线性化波速为 $\sqrt2$。

</div>

<div data-mb-solution="ch01-sol03" data-mb-for="ch01-ex03">

**1.3** 对 $\sigma$ 积分并使 $W(0)=0$，得到
$$
W(w)=\frac{w^2}{2}+\frac{w^3}{3}+\frac{w^4}{12}.
$$
其二阶导数 $W''(w)=(1+w)^2$ 在 $J=(-1,\infty)$ 严格为正，所以在该区间严格凸。若把本构公式延伸到整个实轴，正平方根应为 $|1+w|$，而 $1+w$ 在 $w<-1$ 为负，且 $w=-1$ 处有零特征值，两个特征值不再不同。因此不能把本书的严格正 $c$ 及严格双曲性假设无条件延伸到全实轴。

</div>

<div data-mb-solution="ch01-sol04" data-mb-for="ch01-ex04">

**1.4** 令 $z=x-2t$，则 $w_t=2\sin z,v_x=2\sin z$，故相容方程成立；$v_t=-4\sin z$，且 $(4w)_x=-4\sin z$，故动量方程也成立。$R_+=0$ 恒定，$R_-=-4\cos z$ 沿速度 $2$ 输运，符合不变量关系。由 $W=2w^2$，能量密度 $v^2/2+W=4\cos^2 z$，一个周期上的总能量为 $4\pi$，与时间无关。

</div>

<div data-mb-solution="ch01-sol05" data-mb-for="ch01-ex05">

**1.5** 因 $R_+=v+h(w)=C$，有 $v=C-h(w)$，即 $v_x=-c(w)w_x$。用 $w_t=v_x$ 得 $w_t+c(w)w_x=0$。反过来计算 $v_t=-c(w)w_t=c(w)^2w_x=\sigma'(w)w_x=\partial_x\sigma(w)$。相容和动量方程均满足，且 $R_+$ 恒定，不需对另一族不变量再独立施加条件。

</div>

## 第二章

<div data-mb-solution="ch02-sol01" data-mb-for="ch02-ex01">

**2.1** 初始速度函数为 $c(w_0)=1+\frac14\sin\xi$，所以 $d(\xi)=\frac14\cos\xi$，$m=-1/4$ 且 $T_*=4$。特征映射为
$$
X(t,\xi)=\xi+t(1+\tfrac14\sin\xi).
$$
在 $\xi=\pi/2$ 上有 $X=\pi/2+5t/4$、$w=1/4$。以零为参考，$h(w)=w+w^2/2$，故速度 $v=-h(1/4)=-9/32$。在 $\xi=\pi$ 上有 $X=\pi+t$，而空间导数为 $-(1/4)/(1-t/4)=-1/(4-t)$，仅在 $t<4$ 具有有限值。

</div>

<div data-mb-solution="ch02-sol02" data-mb-for="ch02-ex02">

**2.2** 函数 $c$ 连续可微且严格正，令 $\sigma(w)=\int_0^w c(s)^2ds$ 就得到所需本构。由于初始值范围为 $[-1/2,1/2]$，在此区间有 $c(w)=1$。所以 $c(w_0(\xi))$ 恒为一，命题 2.2 给 $T_*=\infty$。解为
$$
w(x,t)=\tfrac12\sin(x-t).
$$
尽管应变曲线不恒定，且本构在全实轴并非线性，但它只访问了速度函数的常值区间，因此没有由变速引起的经典坐标失效。

</div>

<div data-mb-solution="ch02-sol03" data-mb-for="ch02-ex03">

**2.3** 因为 $c(w_0(\xi))=1+a^2\sin^2\xi$，
$$
d(\xi)=2a^2\sin\xi\cos\xi=a^2\sin2\xi .
$$
于是 $m=-a^2$，$T_*=1/a^2$。在 $\xi=3\pi/4$ 即达到最小值，且 $w_0'=a\cos\xi\ne0$，故定理 2.1 的梯度发散结论成立。参考态 $w=0$ 的 $c'(0)=0$ 仅表示该点的速度一阶变化为零；有限初始状态仍访问其他速度不同的值，因而不能从此单点导数断言全局简单波保持光滑。

</div>

<div data-mb-solution="ch02-sol04" data-mb-for="ch02-ex04">

**2.4** 对定理 2.1 的经典时段，命题 2.3 可用于 $g(w)=w^2$ 和 $g(w)=w^4$。于是
$$
\int_0^{2\pi}w(x,t)^2dx=a^2\int_0^{2\pi}\cos^2x\,dx=\pi a^2,
$$
$$
\int_0^{2\pi}w(x,t)^4dx=a^4\int_0^{2\pi}\cos^4x\,dx=\frac{3\pi a^4}{4}.
$$
最后用倍角公式 $\cos^4x=(3+4\cos2x+\cos4x)/8$。只要经典解仍存在，上述两个读数都与 $t$ 和速度函数 $c$ 无关。

</div>

<div data-mb-solution="ch02-sol05" data-mb-for="ch02-ex05">

**2.5** 若 $R_-=v-h(w)=C$，则 $v=C+h(w)$。第一条方程给 $w_t-c(w)w_x=0$，第二条也可由该式及 $v_t=c(w)w_t=c(w)^2w_x$ 验证。沿速度 $-c(w)$ 的曲线，状态保持 $w_0(\xi)$，所以映射为
$$
X_-(t,\xi)=\xi-t c(w_0(\xi)),\qquad
\partial_\xi X_-=1-t d(\xi).
$$
若 $d_{\max}=\max d>0$，这一导数在 $t<1/d_{\max}$ 时严格正，仍满足周期平移关系而可逆。在首次到达 $1/d_{\max}$ 时，取达最大值的 $\xi_*$；此点 $w_0'(\xi_*)\ne0$，而经典解的空间导数为 $w_0'(\xi)/(1-td(\xi))$，故不能连续可微地经过该时刻。若 $d_{\max}\le0$，周期导数的零积分与连续性使 $d\equiv0$，于是速度为常数 $c_0$，解为全时平移 $w(x,t)=w_0(x+c_0t)$。

</div>
