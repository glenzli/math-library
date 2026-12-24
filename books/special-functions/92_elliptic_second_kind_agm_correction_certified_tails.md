# 第九十二章 第二类完全椭圆积分的 AGM 校正与严格尾证书

第一类完全椭圆积分的算术几何平均算法只要两个变量反复取平均，积分值保持不变；第二类积分却不是同一个不变量。第90、91章已经建立第一类积分的 Landen 参数变换和参数导数，本章通过微分该变换推导第二类积分的精确校正关系。由此可以把第二类积分写成第一类积分乘以一个正项级数的补数，并得到有限迭代下的严格误差夹逼。

## 92.1 下降 Landen 变换中的第二类积分

沿用 $m=k^2\in(0,1)$ 的参数记号，简记 $b=\sqrt{1-m}$、$s=(1+b)/2$，以及
$$
m_1=\left(\frac{1-b}{1+b}\right)^2 .
$$
上一章已经证明
$$
\mathsf K(m_1)=s\mathsf K(m),\qquad
\mathsf E(m)=2m(1-m)\dot{\mathsf K}(m)+(1-m)\mathsf K(m).
$$
其中点表示对括号内参数求导。要得到 $\mathsf E(m_1)$，首先计算 $b'=-1/(2b)$、$s'=-1/(4b)$，以及
$$
\frac{m_1'}{m_1}=-\frac{4b'}{1-b^2}=\frac2{bm},\qquad 1-m_1=\frac{4b}{(1+b)^2}.
$$
微分第一类积分变换，得 $\dot{\mathsf K}(m_1)m_1'=s'\mathsf K(m)+s\dot{\mathsf K}(m)$。代入第二类积分的导数表达式：
$$
\begin{aligned}
\mathsf E(m_1)
&=2m_1(1-m_1)\frac{s'\mathsf K(m)+s\dot{\mathsf K}(m)}{m_1'}
+(1-m_1)s\mathsf K(m)\\
&=(1-m_1)\big[bm(s'\mathsf K+s\dot{\mathsf K})+s\mathsf K\big].
\end{aligned}
$$
再由 $\dot{\mathsf K}=[\mathsf E-b^2\mathsf K]/(2mb^2)$，整理括号为
$$
\frac{s}{2b}\mathsf E+\left(s-\frac m4-\frac{bs}2\right)\mathsf K
=\frac{1+b}{4b}\mathsf E+\frac{1+b}{4}\mathsf K.
$$
乘 $1-m_1$ 得
$$
\boxed{\mathsf E(m_1)=\frac{\mathsf E(m)+b\mathsf K(m)}{1+b}.}
$$
或反向写成 $\mathsf E(m)=(1+b)\mathsf E(m_1)-b\mathsf K(m)$。这和第一类的乘法变换不同，多出一个线性校正。此推导只使用已证明的第一类 Landen 公式和参数导数，不依赖本章稍后推出的第二类 AGM 级数。

## 92.2 AGM 中参数与校正量

从 $a_0=1,b_0=\sqrt{1-m}$ 出发，定义
$$
a_{n+1}=\frac{a_n+b_n}2,\qquad b_{n+1}=\sqrt{a_nb_n}.
$$
由第48章，$a_n$ 非增、$b_n$ 非减，且 $a_n,b_n\to M=\operatorname{AGM}(1,b_0)>0$。设
$$
c_n=\sqrt{a_n^2-b_n^2},\quad m_n=c_n^2/a_n^2,\quad
R_n=\mathsf E(m_n)/\mathsf K(m_n).
$$
特别 $c_0=\sqrt m$；由平均关系直接算出
$$
c_{n+1}=\sqrt{(a_n+b_n)^2/4-a_nb_n}=\frac{a_n-b_n}2.
$$
因 $a_n\ge b_n$，平方根符号无歧义。令 $b=b_n/a_n$，下一参数 $m_{n+1}$ 恰是从 $m_n$ 出发的 $m_1$。同时 $s=a_{n+1}/a_n$。由 92.1 以及 $\mathsf K(m_{n+1})=s\mathsf K(m_n)$，得
$$
R_n=(1+b)s R_{n+1}-b=2s^2R_{n+1}-b.
$$
乘以 $a_n^2$，得到 $a_n^2R_n=2a_{n+1}^2R_{n+1}-a_nb_n$。引入亏量 $D_n=a_n^2(1-R_n)$，计算
$$
\begin{aligned}
D_n&=a_n^2-2a_{n+1}^2+a_nb_n+2D_{n+1}\\
&=\tfrac12(a_n^2-b_n^2)+2D_{n+1}
=\frac{c_n^2}{2}+2D_{n+1}.
\end{aligned}
$$
因此第二类积分的校正项由 AGM 的两项差完全确定。

## 92.3 全级数与余项

**定理。** 对 $0<m<1$，
$$
\boxed{
\mathsf E(m)=\frac\pi{2M}\left(1-\sum_{n=0}^\infty2^{n-1}c_n^2\right).
}
$$
并且若 $S_N=\sum_{n=0}^{N-1}2^{n-1}c_n^2$，则
$$
0\le 1-\frac{\mathsf E(m)}{\mathsf K(m)}-S_N\le 2^N c_N^2.
$$
证明：由积分表达式，
$$
\frac{\mathsf E(m_n)}{\mathsf K(m_n)}
=\frac{\int_0^{\pi/2}(1-m_n\sin^2\theta)(1-m_n\sin^2\theta)^{-1/2}d\theta}
{\int_0^{\pi/2}(1-m_n\sin^2\theta)^{-1/2}d\theta}
$$
是 $1-m_n\sin^2\theta$ 的正权平均，所以 $1-m_n\le R_n\le1$，即 $0\le D_n\le c_n^2$。迭代 92.2 的递推，
$$
D_0=\sum_{n=0}^{N-1}2^{n-1}c_n^2+2^ND_N .
$$
这首先证明有限余项界。还需证明 $2^Nc_N^2\to0$，否则不能将尾项丢掉。令 $d_n=a_n-b_n$，则
$$
d_{n+1}=\frac{(\sqrt{a_n}-\sqrt{b_n})^2}2
=\frac{d_n^2}{2(\sqrt{a_n}+\sqrt{b_n})^2}.
$$
由于 $a_n\le a_0=1$、$b_n\ge b_0>0$，有
$$
\frac{d_{n+1}}{d_n}=\frac{\sqrt{a_n}-\sqrt{b_n}}{2(\sqrt{a_n}+\sqrt{b_n})}
\le \frac{1-\sqrt{b_0}}{2(1+\sqrt{b_0})}=:\eta_0<\tfrac12
$$
（当 $d_n=0$ 时之后均为零，不需除）。又 $c_n^2=(a_n+b_n)d_n\le2d_n$，故 $2^Nc_N^2\le2d_0(2\eta_0)^N\to0$。令 $N\to\infty$，并用 $\mathsf K(m)=\pi/(2M)$ 即得所述级数。证毕。

递推中的 $c_0^2/2=m/2$ 十分重要：若从 $c_1$ 开始加权累积，排除了初始校正，就不会得到第二类积分。

## 92.4 可计算的双边界与二次收敛证书

由 $b_N\le M\le a_N$，
$$
\frac\pi{2a_N}\le\mathsf K(m)\le\frac\pi{2b_N}.
$$
上节同时给 $1-S_N-2^N c_N^2\le\mathsf E/\mathsf K\le1-S_N$。因为积分为正，下界可与零取最大。将两个正因子的夹界相乘，得到
$$
\boxed{
\frac\pi{2a_N}\max(0,1-S_N-2^N c_N^2)
\le\mathsf E(m)\le\frac\pi{2b_N}(1-S_N).
}
$$
特别右端 $1-S_N$ 始终正，因为正积分比加非负余项得到它。我们可以用区间长度作为纯数学的绝对误差证书，而无需通过比较两次计算值接近程度来猜测误差。

进一步由差递推，
$$
d_{n+1}\le\frac{d_n^2}{8b_0}.
$$
因 $d_n\to0$，取 $n_0$ 使 $s_0=d_{n_0}/(8b_0)<1$。归一化后 $s_{j+1}\le s_j^2$，故
$$
d_{n_0+j}\le 8b_0\,s_0^{2^j}.
$$
AGM 共同区间宽 $d_N$ 及第二类校正余项 $2^N c_N^2\le2^{N+1}d_N$ 都由这种双指数尺度最终控制。这就是 AGM 算法的数学二次收敛（这里指差值迭代的二次界），并且明示了依赖初始参数的过渡阶段。若 $m$ 非常靠近一，$b_0$ 很小，不能将收敛界中的 $b_0$ 依赖忽略掉。

浮点数实现时，$c_n^2=a_n^2-b_n^2$ 若直接相减会发生消去，可改用 $(a_n+b_n)d_n$ 或对 $n\ge1$ 用 $c_n=d_{n-1}/2$。差值也可通过上述无减法平方公式更新（初始 $d_0=m/(1+b_0)$），使小差值更易保持精度。严格计算证书还需向外舍入四则运算、开方、$\pi$ 与累积和；本章仅证明实数运算的解析夹逼。

## 习题

<div data-mb-exercise="ch92-ex01">

微分第一类 Landen 关系，严谨推导第二类积分的下降变换，核对 $m_1$ 的导数与代数系数。

</div>
<div data-mb-exercise="ch92-ex02">

证明 AGM 的 $c_{n+1}$ 恒等式及亏量 $D_n=\tfrac12 c_n^2+2D_{n+1}$ 递推。

</div>
<div data-mb-exercise="ch92-ex03">

证明亏量的有限余量界与全级数公式，特别说明为何必须证明 $2^N c_N^2\to0$。

</div>
<div data-mb-exercise="ch92-ex04">

导出有限 AGM 迭代下第二类积分的两侧证书，并以 $N=1$ 写出关于原始参数 $m$ 的显式界。

</div>
<div data-mb-exercise="ch92-ex05">

证明差值平方递推和双指数估计，并说明怎样避免 $a_n^2-b_n^2$ 与初始 $1-b_0$ 的消去误差。

</div>

[本章习题解答](SOLUTIONS.md#第九十二章)
