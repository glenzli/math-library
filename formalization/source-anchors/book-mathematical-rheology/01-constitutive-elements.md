# #h-6052b449882763df 并联与串联元件的本构方程及蠕变标定

命题 #h-9447db9a98a8bd55（两种接法的本构方程）。 任取非空开时间区间 $I$、参数 $E,\eta>0$ 和连续可微的函数 $\varepsilon,\sigma:I\to\mathbb R$。按定义 1.1，$\varepsilon,\sigma$ 能由 Kelvin–Voigt 元件实现，当且仅当
$$
\eta\dot{\varepsilon}+E\varepsilon=\sigma.
$$
它们能由 Maxwell 元件实现，当且仅当
$$
\dot{\sigma}+\frac{E}{\eta}\sigma=E\dot{\varepsilon}.
$$

**证明。** 并联时，两支路都取应变 $\varepsilon$。按定义 1.1 算出支路应力 $E\varepsilon$ 和 $\eta\dot{\varepsilon}$，相加就是第一式。反过来，若第一式成立，取这两个支路应力与共同应变 $\varepsilon$，它们满足元件关系，合成的总应力也正是 $\sigma$。

串联时，弹簧应变为 $\sigma/E$，黏壶应变速率为 $\sigma/\eta$。对应变加法求导，得 $\dot{\varepsilon}=\dot{\sigma}/E+\sigma/\eta$，即第二式。反过来，若第二式成立，取弹簧应变为 $\sigma/E$，黏壶应变为 $\varepsilon-\sigma/E$。后者求导得到 $\sigma/\eta$，所以两支路应力确实都为 $\sigma$，应变之和也确实为 $\varepsilon$。

习题 #h-fa0bdbc4ac91380a（从两次读数反求参数）。 一个从静息态开始的 Kelvin–Voigt 元件承受 $0.24\,\text{kPa}$ 的应力阶跃。在 $2\,\text{s}$ 和 $4\,\text{s}$ 时，总应变恰为 $0.006$ 和 $0.009$。求唯一符合这两个读数的正参数 $E,\eta$，并求 $6\,\text{s}$ 时的应变。

解答 #h-ae245deab790a487（对应 @h-fa0bdbc4ac91380a）。 由命题 1.5，令 $B=S/E$，$r=e^{-2\,\text{s}/\tau}$。正参数保证 $B>0$、$0<r<1$。两次读数满足
$$
B(1-r)=0.006,\qquad B(1-r^2)=0.009.
$$
第二式除以第一式，得到 $1+r=1.5$，故 $r=1/2$、$B=0.012$。于是
$$
E=20\,\text{kPa},\qquad
\tau=\frac{2}{\ln 2}\,\text{s},\qquad
\eta=\frac{40}{\ln 2}\,\text{kPa}\cdot\text{s}.
$$
这组数为正，代回两个读数方程均成立；反过来，任一符合要求的正参数都必须给出同一个 $r$ 和 $B$，从而给出同一个 $\tau$ 和 $E$，所以解唯一。六秒时的指数因子为 $r^3$，应变为 $0.012(1-1/8)=0.0105$。
