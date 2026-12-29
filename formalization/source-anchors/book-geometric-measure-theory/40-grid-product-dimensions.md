# #h-a8ac9088550c471a 积集的盒维数

命题 #h-7ff5214c1921a027（积集盒维数的界）：设 $m,n$ 为正整数，$A\subset\mathbb R^m$、$B\subset\mathbb R^n$ 均有界非空。则
$$
\begin{aligned}
\ell_A+\ell_B
&\le \ell_{A\times B}
\le \min\{\ell_A+u_B,\ u_A+\ell_B\},\\
\max\{\ell_A+u_B,\ u_A+\ell_B\}
&\le u_{A\times B}
\le u_A+u_B.
\end{aligned}
$$

**证明。** 给定 $\varepsilon>0$。按上下极限的定义，对所有充分小的 $\delta>0$，都有
$$
\ell_B-\varepsilon\le h_B(\delta)\le u_B+\varepsilon.
$$
保留 $h_A(\delta)$ 不动，由回顾 5.2 得
$$
h_A(\delta)+\ell_B-\varepsilon
\le h_{A\times B}(\delta)
\le h_A(\delta)+u_B+\varepsilon.
$$
不等式对所有充分小的尺度成立，因此在 $0<\delta<t$ 上取下确界或上确界，再令 $t\downarrow0$，不等号仍保持。分别取下极限和上极限，并令 $\varepsilon\downarrow0$，得到
$$
\ell_A+\ell_B\le\ell_{A\times B}\le\ell_A+u_B,
\qquad
u_A+\ell_B\le u_{A\times B}\le u_A+u_B.
$$
若改为保留 $h_B(\delta)$、用 $\ell_A-\varepsilon$ 和 $u_A+\varepsilon$ 夹住 $h_A(\delta)$，就得到另两个混合界：$\ell_{A\times B}\le u_A+\ell_B$ 和 $\ell_A+u_B\le u_{A\times B}$。合并即得结论。

推论 #h-eaf24a8fd1105c24（一方稳定时的判据）：设正整数 $m,n$，并取有界非空集 $A\subset\mathbb R^m$、$B\subset\mathbb R^n$。若 $A$ 的盒维数存在且为 $s$，则积集的盒维数存在当且仅当 $B$ 的盒维数存在；存在时等于 $s+\dim_{\mathrm B}B$。

**证明。** 第四章练习 4.2 已给出一方有盒维数时的两条公式 $\ell_{A\times B}=s+\ell_B$、$u_{A\times B}=s+u_B$。在本章也可以从命题 5.4 中令 $\ell_A=u_A=s$ 立即读出。两式相减，表明在 $A$ 稳定时，积集的上下盒维数之差恰是 $B$ 的上下盒维数之差。若 $B$ 才是稳定的一方，交换两方即可。
