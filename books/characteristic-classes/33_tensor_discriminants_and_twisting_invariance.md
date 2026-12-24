# 第三十三章　张量积判别式、自对偶 End 丛与线丛扭转

前一章通过根权重分析了外幂、对称幂和 Adams 虚丛的 Chern 类。在研究一般向量丛时，另一个很重要的二次特征量来自自同态丛 $\operatorname{End}(E)$：它的行列式平凡，而第二 Chern 类恰好把原丛的第一、第二 Chern 类按秩组合成一个对线丛扭转不变的判别式。这种量可以把与总体行列式有关的变化从二次 Chern 数据中分离出来。本章推导张量丛的完整前两次 Chern 公式，证明判别式在线丛扭转、对偶及两丛张量中的变换律，并通过分裂丛实例指出它不是任意丛自动具有非负性的量。下一章将用 Riemann–Roch 将它与曲面上丛的 Euler 配对联系。

## 33.1　张量积前两个 Chern 类

设 $E,F$ 为复向量丛，秩分别为 $r,s>0$。记
$$
a=c_1(E),\quad b=c_1(F),\quad u=c_2(E),\quad v=c_2(F).
$$
形式 Chern 根分别为 $x_1,\ldots,x_r$ 和 $y_1,\ldots,y_s$。张量积的根就是所有 $x_i+y_j$。

**定理 33.1（张量积 Chern 公式）。** 有整系数恒等式
$$
c_1(E\otimes F)=s a+r b,
\tag{33.1}
$$
$$
c_2(E\otimes F)=\binom{s}{2}a^2+(rs-1)ab+
\binom{r}{2}b^2+s u+r v.
\tag{33.2}
$$

**证明。** 根的一次和为 $s\sum_i x_i+r\sum_jy_j$，得 (33.1)。根的平方和为
$$
\sum_{i,j}(x_i+y_j)^2
=s\sum_i x_i^2+r\sum_j y_j^2+2ab
=s(a^2-2u)+r(b^2-2v)+2ab.
$$
用 (31.1) 的基本对称多项式恒等式，根一次和的平方减去根二次和的一半为
$$
\frac{(s^2-s)a^2+(r^2-r)b^2+2(rs-1)ab+2su+2rv}{2},
$$
即 (33.2)。所用系数是整数，故由普通分裂原理下降为整数上同调中的公式。证毕。

特别若 $F=L$ 为线丛、$c_1(L)=\ell$，令 $s=1,v=0$，得到
$$
c_1(E\otimes L)=a+r\ell,\qquad
c_2(E\otimes L)=u+(r-1)a\ell+\binom r2\ell^2.
\tag{33.3}
$$
此时所有形式根均按同一 $\ell$ 平移，故这些公式亦可从根的平移直接验证。

## 33.2　从 End 丛定义判别式

**定义 33.2（Chern 判别式）。** 对正秩复丛 $E$ 定义普通次数四的整数上同调类
$$
\Delta(E)=2r\,c_2(E)-(r-1)c_1(E)^2.
\tag{33.4}
$$
有些文献使用归一化量 $\Delta(E)/(2r^2)$ 或符号相反的量，本章始终采用 (33.4)。

**命题 33.3（自同态丛读出判别式）。** 对 $\operatorname{End}(E)=E\otimes E^*$，
$$
c_1(\operatorname{End}(E))=0,\qquad
c_2(\operatorname{End}(E))=\Delta(E).
\tag{33.5}
$$

**证明。** 对偶丛根为 $-x_i$，所以 $c_1(E^*)=-a$、$c_2(E^*)=u$，且对偶秩仍 $r$。将 $s=r,b=-a,v=u$ 代入定理 33.1，第一式为 $ra-ra=0$；第二式的 $a^2$ 系数为
$$
2\binom r2-(r^2-1)=-(r-1),
$$
其余项为 $2r u$，正是 (33.4)。
亦可用 Chern 特征核对。有
$$
\operatorname{ch}_2(E)=\frac{a^2}{2}-u,\qquad
\operatorname{ch}_2(\operatorname{End}(E))
=2r\operatorname{ch}_2(E)-a^2=-\Delta(E).
$$
因 End 丛的第一 Chern 类零，$\operatorname{ch}_2=-c_2$，两式一致。证毕。

还有一个根差描述可帮助理解。由 (33.4) 展开并使用 $c_1=\sum x_i, c_2=\sum_{i<j}x_ix_j$，
$$
\Delta(E)=-\sum_{i<j}(x_i-x_j)^2.
\tag{33.6}
$$
这里平方表示上同调杯积，并非非负的实数平方。因此公式并不能用于推出判别式的符号。不过它清楚显示：判别式只取决于根与根之间的差。

## 33.3　扭转不变性及归一化加法

**定理 33.4（判别式对线丛扭转及对偶不变）。** 对任意复线丛 $L$，
$$
\Delta(E\otimes L)=\Delta(E),\qquad \Delta(E^*)=\Delta(E).
\tag{33.7}
$$

**证明。** 根的共同平移 $x_i\mapsto x_i+c_1(L)$ 不改变根差；对偶使每个差乘负号，平方不变。用 (33.6) 即得两式，并由分裂原理下降为整数上同调恒等式。另一个直接证明是 $\operatorname{End}(E\otimes L)\cong\operatorname{End}(E)$，$\operatorname{End}(E^*)\cong\operatorname{End}(E)^*$，第二 Chern 类不因对偶改变，再用 (33.5)。证毕。

在有理上同调中定义归一化二次量
$$
\delta(E)=\frac{\Delta(E)}{r^2}.
$$

**定理 33.5（张量的归一化判别式加法）。** 对正秩丛 $E,F$，
$$
\Delta(E\otimes F)=s^2\Delta(E)+r^2\Delta(F),
\qquad
\delta(E\otimes F)=\delta(E)+\delta(F).
\tag{33.8}
$$

**证明。** 可从 Chern 特征整理：
$$
\Delta(E)=a^2-2r\operatorname{ch}_2(E).
$$
张量的 Chern 特征乘法给
$$
\operatorname{ch}_2(E\otimes F)
=s\operatorname{ch}_2(E)+r\operatorname{ch}_2(F)+ab.
$$
利用 (33.1) 与秩 $rs$，
$$
\begin{aligned}
\Delta(E\otimes F)
&=(sa+rb)^2-2rs(s\operatorname{ch}_2(E)+r\operatorname{ch}_2(F)+ab)\\
&=s^2(a^2-2r\operatorname{ch}_2(E))
+r^2(b^2-2s\operatorname{ch}_2(F))\\
&=s^2\Delta(E)+r^2\Delta(F).
\end{aligned}
$$
由于 Chern 特征在有理上同调中定义，上述整理本身先给有理公式；为了核对整数整性，亦可直接把 (33.1)–(33.2) 代入 $2rs\,c_2-(rs-1)c_1^2$，同样消去交叉项，所得左右多项式整系数一致，故整数上同调等式成立。再除以 $(rs)^2$ 得归一化加法。证毕。

沿着共同线丛扭转只改变根的平均值，而 $\Delta$ 记录与平均值的偏差，因此归一化张量公式的加法性质正对应两组根差数据组合。

## 33.4　曲面上的数值与符号的边界

设 $X$ 为光滑复射影曲面，记判别式数为 $\Delta(E)[X]$。若 $E=L\oplus M$ 为两线丛直和，由 (33.6)
$$
\Delta(E)=-(c_1(L)-c_1(M))^2.
\tag{33.9}
$$
例如在 $\mathbb{CP}^2$ 取 $E=\mathcal O(1)\oplus\mathcal O(-1)$，根为 $h,-h$，$c_1=0,c_2=-h^2$，因此判别式数 $-4$。若在双射影直线曲面取两根 $h_1-h_2$ 和 $0$，差的平方是 $-2h_1h_2$，判别式数反而为二。因此一般复向量丛的判别式数可正可负。

**外部定理 33.6（Bogomolov 判别式不等式的适用条件）。** 经典 Bogomolov 不等式断言，光滑复射影曲面上关于某个 ample 极化斜率半稳定的无挠层 $E$，在本章符号约定下满足
$$
\Delta(E)[X]\ge0.
\tag{33.10}
$$
对局部自由层，该式正使用以上的 Chern 类定义。此为深刻的稳定性理论结果，本章不证明；前面的分裂例只是揭示不能把稳定性假设删去。具体给定任意丛的数值判别式时，非负只是稳定性的一项必要条件，并不是充分判据。

## 习题

<div data-mb-exercise="ch33-ex01" data-mb-answer="ch33-ex01-answer">

**习题 33.1。** 若 $E,F$ 均秩二且 $c_1(E)=a,c_1(F)=b,c_2(E)=u,c_2(F)=v$，计算张量积的前两个 Chern 类。

</div>

<div data-mb-exercise="ch33-ex02" data-mb-answer="ch33-ex02-answer">

**习题 33.2。** 设秩三丛 $E$ 满足 $c_1=0,c_2=w$，写出 $E\otimes L$ 的两个 Chern 类、判别式及 $\operatorname{End}(E)$ 的第二 Chern 类。

</div>

<div data-mb-exercise="ch33-ex03" data-mb-answer="ch33-ex03-answer">

**习题 33.3。** 证明秩二丛的判别式可写成 $c_1(E)^2-4\operatorname{ch}_2(E)$，并与 (33.4) 核对。

</div>

<div data-mb-exercise="ch33-ex04" data-mb-answer="ch33-ex04-answer">

**习题 33.4。** 若在某曲面上秩二与秩三丛的判别式数分别为八与十八，计算其张量丛的判别式数及归一化数。

</div>

<div data-mb-exercise="ch33-ex05" data-mb-answer="ch33-ex05-answer">

**习题 33.5。** 在 $\mathbb{CP}^2$ 上取 $E=\mathcal O(2)\oplus\mathcal O(-1)$，计算其判别式数，并通过扭转 $\mathcal O(1)$ 再直接计算一次。

</div>

[查看本章题解](SOLUTIONS.md#第三十三章)
