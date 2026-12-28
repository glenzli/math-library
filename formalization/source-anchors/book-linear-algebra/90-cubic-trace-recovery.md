# #h-c963fbb5548d8d08 三阶矩阵的幂迹反推


习题 #h-8b740962b74a248e：设 $A$ 是任意三阶复矩阵，且 $\operatorname{tr} A=3$、$\operatorname{tr} A^2=5$、$\operatorname{tr} A^3=9$。恢复特征多项式，并用 Cayley–Hamilton 幂迹递推求 $\operatorname{tr} A^4$ 和 $\operatorname{tr} A^5$。

解答 #h-8ba1997dee7f264e（对应 @h-8b740962b74a248e）：由 Newton 恒等式逐级得 $c_1=-3$、$c_2=2$、$c_3=0$，因此
$$
p_A(z)=z^3-3z^2+2z=z(z-1)(z-2).
$$
Cayley–Hamilton 给出 $A^3=3A^2-2A$。对 $m\ge 3$ 两边乘 $A^{m-3}$ 并取迹，得 $s_m=3s_{m-1}-2s_{m-2}$，所以 $s_4=17$、$s_5=33$。特征根多重集为 $0,1,2$，也可用相应幂和复核两个值。

原题 `ch199-ex03` 与同册解答 `ch199-ex03-answer` 配对。
