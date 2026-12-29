# #h-fb416d2b7a38ecf1 格网阶梯函数的多维 Prékopa–Leindler 不等式

定理 #h-cb267d74d23b0cf3（格网阶梯函数的多维 Prékopa–Leindler 不等式）：在 $\mathbb R^d$ 中，若格网阶梯函数 $f,g,h$ 满足（20.1）的向量版本，则（20.2）在 $d$ 维积分下仍成立。

**证明。** 对 $d$ 归纳；$d=1$ 已证。记点为 $(\xi,s)$，其中 $s$ 是最后一个坐标，$\xi\in\mathbb R^{d-1}$。设
$$
F(s)=\int f(\xi,s)\,d\xi,\quad
G(r)=\int g(\eta,r)\,d\eta,\quad
H(v)=\int h(\zeta,v)\,d\zeta.
$$
固定 $s,r$ 后，令 $v=(1-t)s+tr$。切片上的点对 $(\xi,s)$、$(\eta,r)$ 满足同一个假设，因此由 $d-1$ 维版本，$H((1-t)s+tr)\ge F(s)^{1-t}G(r)^t$。切片依旧是有限格网阶梯函数，即便 $s,r$ 恰落在切口处也一样。最后 $F,G,H$ 是一维格网阶梯函数，命题 20.1 给它们的积分不等式，Fubini 定理再把积分还原。$\square$
