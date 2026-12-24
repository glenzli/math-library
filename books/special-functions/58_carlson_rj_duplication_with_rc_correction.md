# 第五十八章　Carlson 第三类对称积分的倍换与 RC 修正项

Carlson 第一类积分的倍换不改变积分值，第二类积分的倍换则出现一个正的初等修正项。对一般第三类积分，额外的参数可以与原三个参数完全不同，因而不能通过第一类积分关于某一个根号参数的导数立刻得到公式。下面从原来的倍换换元出发，把第三类积分与新参数积分之间的差严格写为退化积分 $R_C$。证明的关键是识别两个辅助量的平方差为常数，从而使一个看似复杂的差积分化为初等的一维积分。

## 58.1 记号与倍换后的积分差

取 $x,y,z\ge0$，其中至多一个为零；另取 $p>0$。沿用第54章的归一化，记

$$
R_J(x,y,z,p)=\frac32\int_0^\infty
\frac{dt}{(t+p)\sqrt{(t+x)(t+y)(t+z)}}.
$$

令 $\lambda=\sqrt{xy}+\sqrt{yz}+\sqrt{zx}$。先考虑未除以四的新参数

$$
X=x+\lambda,\quad Y=y+\lambda,\quad Z=z+\lambda,\quad P=p+\lambda.
$$

对 $t>0$ 写

$$
a=\sqrt{t+x},\quad b=\sqrt{t+y},\quad c=\sqrt{t+z},
\quad L=ab+bc+ca,\quad u=t+L.
$$

第55章已证明 $u$ 从 $\lambda$ 严格递增到无穷远，且

$$
\frac{du}{\sqrt{(u+x)(u+y)(u+z)}}=\frac{dt}{2abc}.
$$

从 $2R_J(X,Y,Z,P)$ 的定义用积分变量平移写成以 $\lambda$ 为下限的积分，再作上述代换，得

$$
2R_J(X,Y,Z,P)
=3\int_\lambda^\infty
\frac{du}{(u+p)\sqrt{(u+x)(u+y)(u+z)}}
=\frac32\int_0^\infty\frac{dt}{(u+p)abc}.
$$

减去该式与原积分，因 $u=t+L$，设 $r=t+p$，便有

$$
R_J(x,y,z,p)-2R_J(X,Y,Z,P)
=\frac32\int_0^\infty\frac{L}{r(r+L)abc}\,dt.
$$

此时差的被积式为正，原积分与变换后的积分都独立收敛，所以没有不定的无穷量相减。当某根号参数为零时，先在 $t>0$ 内变换，再通过可积的端点极限完成。

## 58.2 构造平方差不变量

定义两个随 $t$ 变化的辅助量

$$
U=r(a+b+c)+abc,\qquad V=r(r+L)^2.
$$

记 $s=a+b+c$。展开 $V-U^2$ 时，使用 $s^2=a^2+b^2+c^2+2L$ 与 $L^2=a^2b^2+b^2c^2+c^2a^2+2abcs$，得到

$$
\begin{aligned}
V-U^2
&=r^3+2r^2L+rL^2-(r^2s^2+2rsabc+a^2b^2c^2)\\
&=r^3-r^2(a^2+b^2+c^2)+r(a^2b^2+b^2c^2+c^2a^2)-a^2b^2c^2\\
&=(r-a^2)(r-b^2)(r-c^2)\\
&=(p-x)(p-y)(p-z)=:\kappa.
\end{aligned}
$$

最后一行说明，平方差 $\kappa$ 与 $t$ 完全无关。其次由 $r'=1$、$a'=1/(2a)$ 等，直接求导得到

$$
2abc\,U'
=2abcs+r(ab+bc+ca)+(a^2b^2+b^2c^2+c^2a^2)
=L(r+L).
$$

各量 $r,L,a,b,c$ 在 $t>0$ 时均为正，所以 $U'>0$。又 $U$ 在 $t\to\infty$ 时趋于无穷，在 $t\downarrow0$ 时趋于正数

$$
U_0=p(\sqrt x+\sqrt y+\sqrt z)+\sqrt{xyz}.
$$

同时 $V_0=p(p+\lambda)^2>0$。由 $V=U^2+\kappa$，可把 58.1 的差式改写为

$$
\frac32\frac{L}{r(r+L)abc}
=3\frac{U'}{r(r+L)^2}=3\frac{U'}{U^2+\kappa}.
$$

于是积分差等于 $3\int_{U_0}^\infty dU/(U^2+\kappa)$。由第57章的退化积分换元公式

$$
R_C(A,B)=\int_{\sqrt A}^\infty \frac{dw}{w^2+B-A},
$$

对 $A=U_0^2,\ B=V_0$ 使用，即得精确值 $3R_C(U_0^2,V_0)$。这个导出过程也适用于 $\kappa<0$：分母在下限处为 $V_0>0$，且随 $U>0$ 增大，所以在积分区间一直为正。

## 58.3 正式的第三类倍换公式

令

$$
x_+=\frac{x+\lambda}{4},\quad y_+=\frac{y+\lambda}{4},\quad
z_+=\frac{z+\lambda}{4},\quad p_+=\frac{p+\lambda}{4}.
$$

由 $R_J$ 的 $-3/2$ 次齐次性，$R_J(X,Y,Z,P)=\tfrac18R_J(x_+,y_+,z_+,p_+)$。因此两步合并得到

$$
\boxed{
R_J(x,y,z,p)=3R_C\bigl(U_0^2,p(p+\lambda)^2\bigr)
+\frac14R_J(x_+,y_+,z_+,p_+).
}
$$

这就是实正参数域内第三类对称积分的倍换。与第二类积分一样，它把值分解成正修正项加缩放的余量。这里 $U_0$ 的平方、$p(p+\lambda)^2$ 的平方因子以及余量的 $1/4$ 缺一不可。

当 $p=z>0$ 时，设 $c_0=\sqrt z$，则

$$
U_0=c_0(c_0+\sqrt x)(c_0+\sqrt y)=c_0(z+\lambda),
\qquad V_0=U_0^2.
$$

由 $R_C(A,A)=A^{-1/2}$，修正项正好变成 $3/(\sqrt z(z+\lambda))$，而新参数 $p_+=z_+$，所以立即恢复第56章第二类积分类的倍换。若四参数全等于 $a_0>0$，$\lambda=3a_0$，$U_0=4a_0^{3/2}$、$V_0=16a_0^3$，新参数仍全等于 $a_0$；右边为 $3/(4a_0^{3/2})+\tfrac14a_0^{-3/2}=a_0^{-3/2}$，与原始积分一致。

## 58.4 一次倍换的实例

取 $(x,y,z,p)=(1,4,9,2)$。三根号分别为 $1,2,3$，所以 $\lambda=11$，$U_0=2(1+2+3)+6=18$，$V_0=2(2+11)^2=338$。于是 $\kappa=338-18^2=14$，也等于 $(2-1)(2-4)(2-9)=14$。公式给出

$$
R_J(1,4,9,2)=3R_C(324,338)
+\frac14R_J(3,15/4,5,13/4).
$$

修正项可按 $R_C$ 的正平方差初等公式进一步计算。新参数最大与最小之差为 $2$，原参数极差为 $8$，因此这一次已使相对差异明显降低。下一章将系统分析连续倍换的余量和误差证书。

## 58.5 习题

<div data-mb-exercise="ch58-ex01">

独立从第一类积分的倍换换元推导第三类积分与 $2R_J(X,Y,Z,P)$ 的差积分，并证明差积分非负。

</div>

<div data-mb-exercise="ch58-ex02">

对 58.2 中的 $U,V$，通过展开证明 $V-U^2=(p-x)(p-y)(p-z)$，并求 $U'$。

</div>

<div data-mb-exercise="ch58-ex03">

利用 58.2 的恒等式严格计算差积分，推导第三类倍换公式；解释 $\kappa<0$ 时换元没有穿越极点的原因。

</div>

<div data-mb-exercise="ch58-ex04">

令 $p=z$，验证一般第三类倍换如何退化为第二类倍换。再验证四参数全等于 $a_0>0$ 时的归一化结果。

</div>

<div data-mb-exercise="ch58-ex05">

对 $(x,y,z,p)=(0,1,4,5)$，计算第一轮的 $\lambda,U_0^2,V_0,\kappa$ 及新四参数，给出以实反三角函数表示的修正项。

</div>

[本章习题解答](SOLUTIONS.md#第五十八章)
