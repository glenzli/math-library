# 习题解答

## 第一章

<div data-mb-solution="derivative-measure-01-quadratic-answer" data-mb-for="derivative-measure-01-quadratic">

**1.1** $f(1)=2$，$f(1+h)=3(1+h)^2-2(1+h)+1=2+4h+3h^2$。故 $Q(h)=4+3h$，极限导数为 $4$。正步长 $1/10$ 给 $43/10$，负步长 $-1/10$ 给 $37/10$，它们与导数的绝对误差都为 $3/10$。

</div>

<div data-mb-solution="derivative-measure-01-tolerance-answer" data-mb-for="derivative-measure-01-tolerance">

**1.2** 按命题 1.1，$Q(h)=12+2h$，$f'(3)=12$，故误差 $2|h|$。要求 $2|h|<1/100$ 时取 $\delta=1/200$，它保证任意非零且 $|h|<1/200$ 的实步长均满足误差要求，而不是只保证一个预先试过的数值。

</div>

<div data-mb-solution="derivative-measure-01-corner-answer" data-mb-for="derivative-measure-01-corner">

**1.3** $f(0)=0$。负步长时 $Q(h)=2h/h=2$，正步长时 $Q(h)=3h/h=3$，两个有限单侧极限不同，故不可导。函数连续，因为任意实数 $x$ 满足 $|f(x)-f(0)|\le3|x|$，它在 $x\to0$ 时趋于零。因此连续不保证导数存在。

</div>

<div data-mb-solution="derivative-measure-01-offset-answer" data-mb-for="derivative-measure-01-offset">

**1.4** 加常数使分子中的两个常数抵消，所以对任意允许的非零步长，$Q_g(h)=Q_f(h)$，导数存在性及数值都保持。若 $g=af$，则 $Q_g(h)=aQ_f(h)$。已知 $f'$ 存在时，若 $a=0$ 则 $Q_g$ 恒零；若 $a\ne0$，差商误差乘 $|a|$，仍趋于零，所以 $g'(x_0)=a f'(x_0)$。

</div>

<div data-mb-solution="derivative-measure-01-cubic-answer" data-mb-for="derivative-measure-01-cubic">

**1.5** 非零步长时 $Q(h)=((1+h)^3-1)/h=3+3h+h^2$。若 $|h|\le1$，则 $|Q(h)-3|\le3|h|+h^2\le4|h|$。对任意 $\varepsilon>0$ 选 $\delta=\min(1,\varepsilon/4)$ 就能控制误差，故导数为 $3$。对题设误差小于 $1/100$，取 $\delta=1/400$ 即可。

</div>

## 第二章

<div data-mb-solution="derivative-measure-02-rounding-answer" data-mb-for="derivative-measure-02-rounding">

**2.1** 公式给出 $R_{0.1}(2.34)=0.1\lfloor23.9\rfloor=2.3$，误差 $-0.04$。$R_{0.1}(2.35)=0.1\lfloor24\rfloor=2.4$，误差 $0.05$。$R_{0.1}(-2.35)=0.1\lfloor-23\rfloor=-2.3$，误差 $0.05$。这是中间点一律朝加号方向取值的约定；若用另一种中间点约定，可改变最后两项的具体符号。三者误差绝对值都不超过 $q/2=0.05$。

</div>

<div data-mb-solution="derivative-measure-02-exact-table-answer" data-mb-for="derivative-measure-02-exact-table">

**2.2** 精确值是 $f(1)=1$、$f(1.001)=1.002001$。用 $q=0.01$ 得读数 $1,1.00$，差商为 $0$。用 $q=0.0001$ 得读数 $1,1.0020$，差商为 $0.0020/0.001=2$。真实导数为 $2$，精确差商为 $2.001$。第一个实验的读数网格较粗，无法识别两个函数值的差别；第二个实验保留了这项差别，体现了纵坐标误差与横向步长是两种不同的量。

</div>

<div data-mb-solution="derivative-measure-02-optimum-answer" data-mb-for="derivative-measure-02-optimum">

**2.3** $|a|=4$，$\varepsilon=0.002$，所以
$$
h_*=\sqrt{0.004/4}=\sqrt{0.001},\qquad
B(h_*)=2\sqrt{0.016}.
$$
用精确小数分数计算三项，
$$
B(0.01)=0.04+0.4=0.44,\quad
B(0.02)=0.08+0.2=0.28,\quad
B(0.04)=0.16+0.1=0.26.
$$
三者最小保证界为 $0.26$，对应允许步长 $0.04$。它不是无限制的 $h_*$，但在提供列表中误差上界最佳。

</div>

<div data-mb-solution="derivative-measure-02-central-answer" data-mb-for="derivative-measure-02-central">

**2.4** 展开三次函数差商，前向为 $3x_0^2+3x_0h+h^2=12+0.6+0.01=12.61$，中心为 $3x_0^2+h^2=12.01$。精确导数是 $12$，所以有限步长误差分别 $0.61,0.01$。前向读数误差上界为 $2(0.001)/0.1=0.02$，中心为 $(0.001)/0.1=0.01$。两种总误差保证界分别 $0.63,0.02$。这没有声称实际读数误差每次都会到达上界。

</div>

<div data-mb-solution="derivative-measure-02-noiseless-answer" data-mb-for="derivative-measure-02-noiseless">

**2.5** 精确前向差商为 $2+h$，误差恰为 $h>0$。任意正步长都可用更小正步长改善，所以正步长中不存在误差最小点（下确界为零）。精确中心差商对任意 $h>0$ 恰好等于导数 $2$，误差为零。可取 $h=0.01$ 计算前向的精确值 $Q_+=2.01$，再将函数值舍到百分之一，得到舍入差商恰为 $2$；此时读数误差正好抵消了有限步长误差。然后用未经舍入的精确函数值计算中心差商，它仍为 $2$，故中心差商的零误差不是偶然舍入抵消，而是二次函数的精确代数恒等式。两种检查必须对精确函数值和读数分别进行。

</div>
