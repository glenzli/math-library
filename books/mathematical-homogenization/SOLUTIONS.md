# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 周期坐标为 $x+1/6$。杆内两个分点分别是 $x=1/6$ 和 $x=5/6$，对应周期坐标 $1/3$ 和 $1$。所以从左到右三段的长度是 $1/6,\,2/3,\,1/3$，系数是 $2,\,6,\,2$。因此
$$
R_{1,1/6}(7/6)=\frac{1/6}{2}+\frac{2/3}{6}+\frac{1/3}{2}
=\frac{13}{36}.
$$
由命题 1.3，$q=-36/13$。温度从左到右上升，三段斜率依次为 $18/13,\,6/13,\,18/13$。从端值 $u(0)=0$ 起逐段积分，得
$$
u(x)=
\begin{cases}
\dfrac{18}{13}x,&0\le x\le \dfrac16,\\[4pt]
\dfrac3{13}+\dfrac6{13}\left(x-\dfrac16\right),
&\dfrac16\le x\le \dfrac56,\\[4pt]
\dfrac7{13}+\dfrac{18}{13}\left(x-\dfrac56\right),
&\dfrac56\le x\le \dfrac76.
\end{cases}
$$
两分点的温度分别为 $3/13$ 和 $7/13$，右端温度为 $1$。按定义 1.4，有限区间的等效系数为 $(7/6)/(13/36)=42/13$。按定理 1.7，一个周期的调和平均是
$$
\left(\frac{1/3}{2}+\frac{2/3}{6}\right)^{-1}=\frac{18}{5}.
$$
本题的 $42/13$ 比 $18/5$ 小。整周期之后多出的 $1/6$ 单元落在系数较低的层里，提高了全段倒数的平均值。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 由定理 1.7 的整周期结论，
$$
H=\left(\sum_{i=1}^k\frac{p_i}{c_i}\right)^{-1}.
$$
调换层的次序只是重排求和项，不改变它们的和。令 $m=1/H$。展开 $Mm$，并用 $1=(\sum_i p_i)^2$，得到
$$
Mm-1
=\sum_{i<j}p_i p_j\left(\frac{c_i}{c_j}+\frac{c_j}{c_i}-2\right)
=\sum_{i<j}p_i p_j\frac{(c_i-c_j)^2}{c_i c_j}\ge0.
$$
由于 $m>0$，这等价于 $M\ge H$。等号成立当且仅当每一对正厚度层的系数都相等；零厚度层不受限制。若只有一层厚度为正，求和没有非零项，等号自然成立。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 记 $f=b-m$。由引理 1.6，$\int_\theta^{\theta+1}f(y)\,dy=0$。因此
$$
\frac{E(x)}{\varepsilon}
=\int_\theta^{\theta+r_x} f(y)\,dy
=-\int_{\theta+r_x}^{\theta+1} f(y)\,dy.
$$
由定理 1.7 的证明，$|f|\le D$。分别用两个积分区间的长度估计，再取较小者，就得 $|E(x)|\le\varepsilon D\min\{r_x,1-r_x\}$。

为选择相位，令 $G(t)=\int_0^t f(y)\,dy$，其中 $t<0$ 时取反向积分。积分界给出 $|G(t)-G(s)|\le D|t-s|$，故 $G$ 连续。引理 1.6 又给出 $G(t+1)-G(t)=0$。因此 $G$ 在 $[0,1]$ 上取得的最大值和最小值也是全实轴上的最大值和最小值。设它们分别在 $\theta_{\max}$ 和 $\theta_{\min}$ 取得。令 $r=r_L$，则
$$
G(\theta_{\max}+r)-G(\theta_{\max})\le0,\qquad
G(\theta_{\min}+r)-G(\theta_{\min})\ge0.
$$
由介值定理，连续函数 $\theta\mapsto G(\theta+r)-G(\theta)$ 在 $[0,1]$ 内至少有一个零点。取该点为相位，定理 1.7 的公式给出 $E(L)=0$，故 $R_{\varepsilon,\theta}(L)=Lm$。再由定义 1.4，$A_{\varepsilon,\theta}(L)=A_*$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 这里 $m=5/8$。令 $r=1/\varepsilon-\lfloor 1/\varepsilon\rfloor$。例 1.5 中，$b-m$ 在前半周期为 $3/8$，在后半周期为 $-3/8$，所以
$$
g(r)=\int_0^r(b(y)-m)\,dy
=\frac38
\begin{cases}
r,&0\le r\le 1/2,\\
1-r,&1/2\le r<1.
\end{cases}
$$
由定理 1.7，$R_{\varepsilon,0}(1)=m+\varepsilon g(r)$。于是按定义 1.4，
$$
\frac{A_{\varepsilon,0}(1)-A_*}{\varepsilon}
=-\frac{g(r)}{m\bigl(m+\varepsilon g(r)\bigr)}.
$$
因为 $0\le g(r)\le 3/16$，右侧始终介于 $-(3/16)/m^2=-12/25$ 与 $0$ 之间。反过来，对任何 $z\in[-12/25,0]$，都可以选 $r_0\in[0,1/2]$ 使 $-g(r_0)/m^2=z$，因为 $g$ 在该区间从 $0$ 线性增到 $3/16$。取 $\varepsilon_n=1/(n+r_0)$，它的倒数的小数部分恒为 $r_0$；代入上式便得到极限 $z$。因此全部子列极限恰为 $[-12/25,0]$。其中有非零值，所以误差不是 $o(\varepsilon)$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 因为 $L/\varepsilon=n$，由定理 1.7，等效系数恰为 $8/5$。按定义 1.4 和给定端温，通量也是 $8/5$。定义 1.2 的导热定律给出：每个周期的前半段上 $u_n'=-8/5$，后半段上 $u_n'=-2/5$。因此误差 $u_n(x)-(1-x)$ 的斜率依次为 $-3/5$ 和 $3/5$。

误差从左端的零出发，每个周期先下降 $(3/5)(1/(2n))$，再上升同样多，所以每个周期的末端又回到零。最大绝对误差出现在各周期的中点，等于 $3/(10n)$。另一方面，除去不影响积分的分点，$|u_n'+1|$ 恒等于 $3/5$，故
$$
\int_0^1 |u_n'(x)+1|\,dx=\frac35.
$$
两者不矛盾：计算温度差时，正负斜率误差在每个周期内相互抵消；先取斜率误差的绝对值再积分，就没有这种抵消了。

</div>
