# #h-04729f6e2265cb5a 中项拟群的 Toyoda–Bruck 仿射表示

教材来源：Git 修订 `9d25a70dae453d22eb61256702227f264994e9b6` 的 `books/universal-algebra/46_medial_quasigroups_and_affine_toyoda_bruck.md`，第 7–98 行。拟群是非空集合上的二元运算 $*$，每个左平移 $L_a(x)=a*x$、右平移 $R_b(x)=x*b$ 都为双射。中项律为 $(x*y)*(z*w)=(x*z)*(y*w)$。

定理 #h-068f7a02e55840aa（Toyoda–Bruck 表示）：非空集合上的二元运算 $*$ 是满足中项律的拟群，当且仅当在**同一底集合**上存在一个交换群结构 $(Q,+,0)$、两个可逆的加法自同构 $S,T$ 与 $c_0\in Q$，满足 $ST=TS$ 且
$$
x*y=Sx+Ty+c_0.
$$

证明：固定 $a,b\in Q$，令 $0=a*b,\ \alpha=R_b,\ \beta=L_a$，定义 $x+y=\alpha^{-1}(x)*\beta^{-1}(y)$。由于两个平移可逆，新运算仍为拟群，且 $0+x=x=x+0$，原运算恰为 $x*y=\alpha(x)+\beta(y)$。

固定任意 $d$，选 $c,e$ 使 $c*d=b,\ e*c=a$。原中项律给
$$
R_b(u*v)=R_c(u)*R_d(v),\quad
L_a(u*v)=L_e(u)*L_c(v),\quad
L_aR_d(t)=R_bL_e(t).
$$
各平移可逆，故
$$
\alpha^{-1}(r*s)=R_c^{-1}r*R_d^{-1}s,\quad
\beta^{-1}(r*s)=L_e^{-1}r*L_c^{-1}s,\quad
R_d^{-1}\beta^{-1}=L_e^{-1}\alpha^{-1}.
$$
记 $P=R_c^{-1}\alpha^{-1}$、$W=R_d^{-1}\beta^{-1}=L_e^{-1}\alpha^{-1}$、$U=L_c^{-1}\beta^{-1}$，则
$$
(x+y)+(z+w)=(Px*Wy)*(Wz*Uw)=(Px*Wz)*(Wy*Uw)=(x+z)+(y+w).
$$
利用两侧单位元，令首尾输入取零给交换律，令第三输入取零给结合律；由新拟群的右平移双射性选取 $-x$ 使 $-x+x=0$。这些等式直接构造同一底集上的交换群结构。

代入原中项律，得到
$$
\alpha(\alpha x+\beta y)-\alpha(\alpha x+\beta z)
=\beta(\alpha y+\beta w)-\beta(\alpha z+\beta w).
$$
固定 $y,z,w$，由 $\alpha,\beta$ 满射可使 $\alpha x=t$、$\beta y=u$、$\beta z=0$。与令 $t=0$ 的等式比较，推出 $\alpha(t+u)-\alpha(t)=\alpha(u)-\alpha(0)$。固定 $x,y,z$，使 $\alpha y=u$、$\alpha z=0$，改变 $\beta w=t$，同理得到 $\beta(t+u)-\beta(t)=\beta(u)-\beta(0)$。于是 $S(t)=\alpha(t)-\alpha(0)$、$T(t)=\beta(t)-\beta(0)$ 是加法自同构，取 $c_0=\alpha(0)+\beta(0)$ 便得所需仿射公式。将仿射公式代入中项律并取 $x=z=w=0$，在交换群中消去共同项，得 $S(Ty)=T(Sy)$。

反向，已知两自同构的仿射公式，可用群减法及自同构的逆显式解左右方程：未知第二输入时 $y=T^{-1}(v-Sx-c_0)$，未知第一输入时 $x=S^{-1}(v-Ty-c_0)$，并且分别验证是双向逆。因此所有平移双射。最后展开中项律，利用 $S,T$ 保持加法且相互交换，消去公共项即得中项律。
