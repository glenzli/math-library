# #h-70c6d93e07c2b9bb 平方与逆矩阵透视的数值习题

习题 #h-80e5bbbdf9f0acaf：对 $A=\operatorname{diag}(2,6)$、$B=\operatorname{diag}(1,3)$，计算平方与逆透视，并验证各对角方向的标量公式。

解答 #h-70cc248083305837（对应 @h-80e5bbbdf9f0acaf）：归一化矩阵为 $\operatorname{diag}(2,2)$。归一化后的平方与逆分别为 $\operatorname{diag}(4,4)$ 和 $\operatorname{diag}(1/2,1/2)$。恢复尺度后，平方透视为 $\operatorname{diag}(4,12)$，对应 $a_i^2/b_i$；逆透视为 $\operatorname{diag}(1/2,3/2)$，对应 $b_i^2/a_i$。

习题 #h-cfea887dc0e82cb9：对一阶矩阵对 $(A_1,B_1)=(2,1)$ 与 $(A_2,B_2)=(3,4)$，求平方透视在权重 $1/2$ 下的两侧并比较。

解答 #h-68b950848271a445（对应 @h-cfea887dc0e82cb9）：两平均输入都是 $5/2$，左侧平方透视为 $5/2$。两原输入的平方透视分别为 $4$ 和 $9/4$，右侧平均为 $25/8$，且 $5/2<25/8$。

原始题目 `ch177-ex01`、`ch177-ex02` 分别与同册解答 `ch177-ex01-answer`、`ch177-ex02-answer` 配对。
