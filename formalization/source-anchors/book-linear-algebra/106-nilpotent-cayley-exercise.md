# #h-dadc43606b55d140 平方为零的扰动与一步 Newton 迭代

习题 #h-c28ffaf5940f842b：令 $B=I+N$，其中 $N^2=0$。求第一步 Newton 符号迭代，并给出 Cayley 变换的解释。

解答 #h-bfc49b5e01cc6199（对应 @h-c28ffaf5940f842b）：$(I+N)^{-1}=I-N$，所以第一步是 $I$，其后保持 $I$。$(B+I)^{-1}=\frac12I-\frac14N$，Cayley 变换为 $R=\frac12N$，且 $R^2=0$。因此第一步的逆 Cayley 公式同样给出 $I$。

原题 `ch194-ex03` 与同册解答 `ch194-ex03-answer` 配对。
